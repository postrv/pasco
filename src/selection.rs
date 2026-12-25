//! Checked source-level tagged selection. The host is the only caller of
//! execution and rollback. Proposers have a metered submission interface.
use crate::digest::{Digest, Hasher};
use crate::evolution::{Action, Cost, Declined, GraphPolicy, ProofService, Record};
use crate::frontend::{CompiledFlock, SelectionKind};
use crate::graph::wire::GraphHead;
use crate::logbook::{Archive, binding, parse};
use crate::proof::{Merge, ProofError, SelectionContract, VerifyFuel, wire::encode_upgrade_width};
use crate::protocol::Decision;
use crate::selection_protocol::{self as protocol, Kind, REPLY_HEADER, Request};
use crate::tags::{MinSheepCanonical, MinSheepIndependent, RuntimeFlock, Tag};
use crate::{Arena, Fuel};

/// The caller owns this service. Neither the proof checker nor the optimizer
/// gets a flock. Flock values are supplied only to the owner-side run method.
pub struct FlockSession {
    engine: Engine,
    policy: GraphPolicy,
    archive: Archive,
}

// Direct two-variant dispatch avoids vtable indirection on the execution path
// while keeping all lemma tables and admissions typed by the original observation.
enum Engine {
    Canonical(ProofService<MinSheepCanonical, 0>),
    Independent(ProofService<MinSheepIndependent, 0>),
}

fn admit_service<C: SelectionContract<Output = Tag>>(
    service: &mut ProofService<C, 0>,
    kind: Kind,
    frame: &[u8],
    fuel: &mut VerifyFuel,
) -> Result<(), Declined> {
    match kind {
        Kind::Lemma => {
            let before = service.revision();
            service
                .register_lemma_bytes(frame, fuel)
                .map_err(|_| Declined)?;
            if service.revision() == before {
                return Err(Declined);
            }
            Ok(())
        }
        Kind::Upgrade => service.auto_upgrade(fuel).try_upgrade(frame),
    }
}

impl Engine {
    fn records(&self) -> &[Record] {
        match self {
            Self::Canonical(s) => s.history(),
            Self::Independent(s) => s.history(),
        }
    }
    fn verify(&self) -> bool {
        match self {
            Self::Canonical(s) => s.verify_chain(),
            Self::Independent(s) => s.verify_chain(),
        }
    }
    fn cost(&self) -> Cost {
        match self {
            Self::Canonical(s) => s.cost(),
            Self::Independent(s) => s.cost(),
        }
    }
    fn snapshot(&self) -> Result<Vec<u8>, ProofError> {
        match self {
            Self::Canonical(s) => {
                encode_upgrade_width::<MinSheepCanonical>(s.width(), s.revision(), s.program(), &[])
            }
            Self::Independent(s) => encode_upgrade_width::<MinSheepIndependent>(
                s.width(),
                s.revision(),
                s.program(),
                &[],
            ),
        }
    }
    fn lemmas(&self) -> Vec<Digest> {
        match self {
            Self::Canonical(s) => s.lemma_digests().collect(),
            Self::Independent(s) => s.lemma_digests().collect(),
        }
    }
    fn admit(&mut self, kind: Kind, frame: &[u8], fuel: &mut VerifyFuel) -> Result<(), Declined> {
        match self {
            Self::Canonical(s) => admit_service(s, kind, frame, fuel),
            Self::Independent(s) => admit_service(s, kind, frame, fuel),
        }
    }
    fn restore(&mut self) -> Result<(), Declined> {
        match self {
            Self::Canonical(s) => s.rollback().map_err(|_| Declined),
            Self::Independent(s) => s.rollback().map_err(|_| Declined),
        }
    }
    #[inline(always)]
    fn execute(
        &self,
        input: &RuntimeFlock,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Tag, crate::proof::RunError> {
        match self {
            Self::Canonical(s) => s.run_runtime_in(input, arena, fuel),
            Self::Independent(s) => s.run_runtime_in(input, arena, fuel),
        }
    }
}

fn deploy<C: SelectionContract<Output = Tag>>(
    source: &CompiledFlock,
) -> Result<ProofService<C, 0>, &'static str> {
    let initial: Vec<_> = (1..source.width).map(|i| Merge(0, i)).collect();
    ProofService::<C, 0>::deploy_runtime(
        source.width,
        &initial,
        source.fuel - source.width,
        source.policy.objective,
        source.policy.limits,
        &mut VerifyFuel::new(2 * source.width),
    )
    .map_err(|_| "Tagged deployment failed.")
}

impl FlockSession {
    pub fn open(source: &CompiledFlock, saved: Option<&[u8]>) -> Result<Self, &'static str> {
        let engine = match source.kind {
            SelectionKind::Canonical => Engine::Canonical(deploy::<MinSheepCanonical>(source)?),
            SelectionKind::Independent => {
                Engine::Independent(deploy::<MinSheepIndependent>(source)?)
            }
        };
        let mut h = Hasher::new();
        h.update(b"Pasco flock v1\0");
        h.update(
            binding(
                &source.name,
                engine.records().first().ok_or("Missing deployment.")?,
            )
            .as_bytes(),
        );
        h.update(&(source.policy.max_verify as u64).to_le_bytes());
        let id = h.finalize();
        // The left-fold anchor is implied by the source and committed in
        // the deployment record, even when wider than a reply's byte cap.
        let mut session = Self {
            engine,
            policy: source.policy,
            archive: Archive {
                source: id,
                frames: vec![Vec::new()],
            },
        };
        if let Some(bytes) = saved {
            // Bound total replay verification work even if a crafted source
            // declares an arbitrarily large verify limit.
            const MAX_REPLAY_VERIFY: usize = 2_000_000;
            let mut replay_budget = VerifyFuel::new(MAX_REPLAY_VERIFY);
            for (index, entry) in parse(bytes, id)?.into_iter().enumerate() {
                let bad = "Invalid tagged logbook record.";
                match entry.header.get(4).copied() {
                    Some(n)
                        if n == Action::Deploy as u8 && index == 0 && entry.frame.is_empty() => {}
                    Some(n)
                        if n == Action::Rollback as u8 && index > 0 && entry.frame.is_empty() =>
                    {
                        session.rollback().map_err(|_| bad)?
                    }
                    Some(n) if index > 0 => {
                        let kind = if n == Action::RegisterLemma as u8 {
                            Kind::Lemma
                        } else if n == Action::Upgrade as u8 {
                            Kind::Upgrade
                        } else {
                            return Err(bad);
                        };
                        let reply = protocol::encode_reply(session.head(), kind, entry.frame)
                            .map_err(|_| bad)?;
                        session
                            .submit(&mut replay_budget, &reply)
                            .map_err(|_| bad)?;
                    }
                    _ => return Err(bad),
                }
                if session.history().get(index).map(Record::canonical_bytes) != Some(entry.header) {
                    return Err(bad);
                }
            }
            if !session.verify_chain() {
                return Err("Invalid tagged logbook chain.");
            }
        }
        Ok(session)
    }

    pub fn history(&self) -> &[Record] {
        self.engine.records()
    }
    pub fn verify_chain(&self) -> bool {
        self.engine.verify()
    }
    pub fn head(&self) -> GraphHead {
        GraphHead {
            revision: self.history().len() as u64,
            digest: self.history().last().map_or(Digest::ZERO, |r| r.digest),
        }
    }
    pub fn cost(&self) -> Cost {
        self.engine.cost()
    }
    pub fn request(&self, previous: Decision) -> Result<Request, ProofError> {
        Ok(Request {
            previous,
            objective: self.policy.objective,
            cost: self.cost(),
            max_verify: self.policy.max_verify,
            max_bytes: self.policy.limits.max_proof_bytes,
            head: self.head(),
            snapshot: self.engine.snapshot()?,
            lemmas: self.engine.lemmas(),
        })
    }
    pub fn submit(&mut self, balance: &mut VerifyFuel, reply: &[u8]) -> Result<(), Declined> {
        let amount = balance.remaining().min(self.policy.max_verify);
        let mut fuel = VerifyFuel::new(amount);
        let result = self.admit(reply, &mut fuel);
        balance
            .reserve(&[amount - fuel.remaining()])
            .map_err(|_| Declined)?;
        result
    }
    fn admit(&mut self, reply: &[u8], fuel: &mut VerifyFuel) -> Result<(), Declined> {
        fuel.reserve(&[1]).map_err(|_| Declined)?;
        if reply.len() > REPLY_HEADER + self.policy.limits.max_proof_bytes {
            return Err(Declined);
        }
        fuel.reserve(&[REPLY_HEADER.min(reply.len())])
            .map_err(|_| Declined)?;
        let (kind, frame) = protocol::decode_reply(reply, self.head()).map_err(|_| Declined)?;
        self.engine.admit(kind, frame, fuel)?;
        self.archive.frames.push(frame.to_vec());
        Ok(())
    }
    pub fn rollback(&mut self) -> Result<(), &'static str> {
        self.engine
            .restore()
            .map_err(|_| "No active selection upgrade to roll back.")?;
        self.archive.frames.push(Vec::new());
        Ok(())
    }
    pub fn encode(&self) -> Result<Vec<u8>, &'static str> {
        self.archive.encode(self.history())
    }
    #[inline(always)]
    pub fn run_in(
        &self,
        input: &RuntimeFlock,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Tag, crate::proof::RunError> {
        self.engine.execute(input, arena, fuel)
    }
}
