//! Dependency-free SHA-256 (FIPS 180-4) for tamper-evident revision chains
//! and content-addressed proof artifacts.

use std::fmt;

const INIT: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

const K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// A 256-bit SHA-256 commitment.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Digest([u8; 32]);

impl Digest {
    pub const ZERO: Self = Self([0; 32]);

    pub(crate) fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Accept exactly the canonical lowercase hex emitted by [`Digest`].
impl std::str::FromStr for Digest {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        const BAD: &str = "expected a digest of 64 lowercase hexadecimal digits";
        if s.len() != 64
            || !s
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err(BAD);
        }
        let mut out = [0; 32];
        for (byte, hex) in out.iter_mut().zip(s.as_bytes().as_chunks::<2>().0) {
            *byte = u8::from_str_radix(std::str::from_utf8(hex).map_err(|_| BAD)?, 16)
                .map_err(|_| BAD)?;
        }
        Ok(Self(out))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({self})")
    }
}

/// Streaming SHA-256 hasher with fixed stack state and no allocations.
#[derive(Clone)]
pub struct Hasher {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Hasher {
    pub fn new() -> Self {
        Self {
            state: INIT,
            buf: [0; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    pub fn update(&mut self, mut input: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(input.len() as u64);
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if let Some((head, tail)) = input.split_at_checked(need) {
                if let Some(dst) = self.buf.get_mut(self.buf_len..64) {
                    dst.copy_from_slice(head);
                }
                let block = self.buf;
                compress(&mut self.state, &block);
                self.buf_len = 0;
                input = tail;
            } else {
                if let Some(dst) = self.buf.get_mut(self.buf_len..self.buf_len + input.len()) {
                    dst.copy_from_slice(input);
                }
                self.buf_len += input.len();
                return;
            }
        }
        let (blocks, rem) = input.as_chunks::<64>();
        for block in blocks {
            compress(&mut self.state, block);
        }
        if !rem.is_empty() {
            if let Some(dst) = self.buf.get_mut(..rem.len()) {
                dst.copy_from_slice(rem);
            }
            self.buf_len = rem.len();
        }
    }

    pub fn finalize(mut self) -> Digest {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.update(&[0x80]);
        if self.buf_len > 56 {
            if let Some(pad) = self.buf.get_mut(self.buf_len..64) {
                pad.fill(0);
            }
            let block = self.buf;
            compress(&mut self.state, &block);
            self.buf_len = 0;
        }
        if let Some(pad) = self.buf.get_mut(self.buf_len..56) {
            pad.fill(0);
        }
        if let Some(len_slot) = self.buf.get_mut(56..64) {
            len_slot.copy_from_slice(&bit_len.to_be_bytes());
        }
        let block = self.buf;
        compress(&mut self.state, &block);
        let mut out = [0u8; 32];
        let (words, _) = out.as_chunks_mut::<4>();
        for (word, slot) in self.state.iter().zip(words.iter_mut()) {
            *slot = word.to_be_bytes();
        }
        Digest(out)
    }
}

pub fn sha256(bytes: &[u8]) -> Digest {
    let mut hasher = Hasher::new();
    hasher.update(bytes);
    hasher.finalize()
}

fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 16];
    let (words, _) = block.as_chunks::<4>();
    for (slot, bytes) in w.iter_mut().zip(words.iter()) {
        *slot = u32::from_be_bytes(*bytes);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;

    macro_rules! round {
        ($ki:expr, $wi:expr) => {{
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add($ki)
                .wrapping_add($wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }};
    }

    let ([k0, k1, k2, k3], _) = K.as_chunks::<16>() else {
        return;
    };
    for (&ki, &wi) in k0.iter().zip(w.iter()) {
        round!(ki, wi);
    }

    // Sliding 16-word message schedule with fixed offsets avoids bounds checks.
    for k_chunk in [k1, k2, k3] {
        let [
            mut w0,
            mut w1,
            mut w2,
            mut w3,
            mut w4,
            mut w5,
            mut w6,
            mut w7,
            mut w8,
            mut w9,
            mut w10,
            mut w11,
            mut w12,
            mut w13,
            mut w14,
            mut w15,
        ] = w;
        macro_rules! extend {
            ($dst:ident, $m15:ident, $m7:ident, $m2:ident) => {{
                let s0 = $m15.rotate_right(7) ^ $m15.rotate_right(18) ^ ($m15 >> 3);
                let s1 = $m2.rotate_right(17) ^ $m2.rotate_right(19) ^ ($m2 >> 10);
                $dst = $dst.wrapping_add(s0).wrapping_add($m7).wrapping_add(s1);
            }};
        }
        extend!(w0, w1, w9, w14);
        extend!(w1, w2, w10, w15);
        extend!(w2, w3, w11, w0);
        extend!(w3, w4, w12, w1);
        extend!(w4, w5, w13, w2);
        extend!(w5, w6, w14, w3);
        extend!(w6, w7, w15, w4);
        extend!(w7, w8, w0, w5);
        extend!(w8, w9, w1, w6);
        extend!(w9, w10, w2, w7);
        extend!(w10, w11, w3, w8);
        extend!(w11, w12, w4, w9);
        extend!(w12, w13, w5, w10);
        extend!(w13, w14, w6, w11);
        extend!(w14, w15, w7, w12);
        extend!(w15, w0, w8, w13);
        w = [
            w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        ];
        for (&ki, &wi) in k_chunk.iter().zip(w.iter()) {
            round!(ki, wi);
        }
    }

    let deltas = [a, b, c, d, e, f, g, h];
    for (word, delta) in state.iter_mut().zip(deltas) {
        *word = word.wrapping_add(delta);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_fips_180_4_test_vectors() {
        assert_eq!(
            sha256(b"").to_string(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256(b"abc").to_string(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq").to_string(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // Streaming update across arbitrary chunk boundaries matches one-shot.
        let mut h = Hasher::new();
        for chunk in [
            b"abcd".as_slice(),
            b"bcdecdefdefgefghfghighijhijkijkljklmklmn",
            b"lmnomnopnopq",
        ] {
            h.update(chunk);
        }
        assert_eq!(
            h.finalize().to_string(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // One million 'a' bytes (FIPS 180-4 long message vector).
        let block = [b'a'; 1000];
        let mut long = Hasher::new();
        for _ in 0..1000 {
            long.update(&block);
        }
        assert_eq!(
            long.finalize().to_string(),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }
}

// Check functional interoperability of both entry points on the standard
// short test vector, for every possible split between two streaming writes.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(66)]
fn sha256_streaming_vector() {
    let mut hasher = Hasher::new();
    // Each call sees a fixed slice, keeping the compression loop bounded
    // to the actual single block during model checking.
    match kani::any::<u8>() & 3 {
        0 => {
            hasher.update(b"");
            hasher.update(b"abc");
        }
        1 => {
            hasher.update(b"a");
            hasher.update(b"bc");
        }
        2 => {
            hasher.update(b"ab");
            hasher.update(b"c");
        }
        _ => {
            hasher.update(b"abc");
            hasher.update(b"");
        }
    }
    let mut single = Hasher::new();
    single.update(b"abc");
    assert!(hasher.state == single.state && hasher.buf == single.buf);
    assert!(hasher.buf_len == single.buf_len && hasher.total_bytes == single.total_bytes);
    let expected = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
        0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
        0x15, 0xad,
    ];
    assert!(sha256(b"abc").0 == expected);
}
