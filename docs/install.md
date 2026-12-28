# Install Pasco 0.2.1

Read the [MIT + NO CLAUDE license](../LICENSE) before using or redistributing
Pasco. Each [release](https://github.com/postrv/pasco/releases/tag/v0.2.1)
archive includes the license, a standalone CLI, a Python evaluation example
with its law, the [single-file pytest helper](pytest.md) and
[review tooling](review.md).

| Pilot platform | Archive |
| --- | --- |
| Ubuntu 24.04 x86-64 | `pasco-0.2.1-x86_64-unknown-linux-gnu.tar.gz` |
| macOS 15 Apple Silicon | `pasco-0.2.1-aarch64-apple-darwin.tar.gz` |

These are the minimum supported platform versions for this pilot. Other
platforms can try a source build. The binary needs no Rust, Lean or Python
installation. The example and review tool use Python 3.10 or newer with the
standard library. Reviewing a Git repository also requires Git.

## Download and try the CLI

In Bash, run the following in a fresh directory. It uses `curl`, `tar` and
`shasum`. Use a native Apple Silicon shell on macOS.

On macOS, use the `curl` instructions below and verify the checksum.
The binary is ad hoc signed and has no Apple notarization, so
[Gatekeeper](https://support.apple.com/en-us/102445) may block a browser
download. If your organization requires notarization, use an approved
source build or wait for a notarized release.

```bash
install_pasco_demo() {
    local version=0.2.1 target bundle archive url expected actual
    case "$(uname -sm)" in
        "Linux x86_64") target=x86_64-unknown-linux-gnu ;;
        "Darwin arm64") target=aarch64-apple-darwin ;;
        *) echo "Try the source build on this platform" >&2; return 1 ;;
    esac
    bundle="pasco-$version-$target"
    archive="$bundle.tar.gz"
    url="https://github.com/postrv/pasco/releases/download/v$version"
    curl -fsSL "$url/$archive" -o "$archive" || return 1
    curl -fsSL "$url/$archive.sha256" -o "$archive.sha256" || return 1
    expected=$(cat "$archive.sha256") || return 1
    actual=$(shasum -a 256 "$archive") || return 1
    if [[ $actual != "$expected" ]]; then
        echo "SHA-256 mismatch. Discard the download." >&2
        return 1
    fi
    tar -xzf "$archive" || return 1
    cd "$bundle" || return 1
    export PATH="$PWD/bin:$PATH"
    pasco --version
}
install_pasco_demo
```

Expect `pasco 0.2.1`. The command adds this version to the current shell's
search path. To keep it, move the extracted directory to a stable location
and add its `bin` directory to your shell's `PATH`. Keep the license alongside
the binary. The checksum detects download errors. It comes from the same
publisher as the archive. For automation, record the approved digest
separately and compare every installation against that pin.

Run the example from inside the extracted directory. The example uses
an existing `PASCO` environment variable in preference to `PATH`. Unset
it first to exercise the installed version. The first command
deliberately fails with exit 1 and saves a synthetic input. The other two
check the corrected Python function against that input and the whole suite.

```sh
python3 -I examples/test_evaluation.py --floor 39 --save failure.json
python3 -I examples/test_evaluation.py --fixture failure.json
python3 -I examples/test_evaluation.py
```

Use `pasco --help` to list commands and `pasco cases --help` for case
generation.

## Build from a source checkout

Use Rust 1.98.0 with Cargo, the toolchain used for the release. The CLI
build has no third-party dependencies. From the repository root run

```sh
cargo build --locked --offline --release --bin pasco
target/release/pasco --version
PASCO=target/release/pasco python3 -I examples/test_evaluation.py
```

To produce the same archive layout locally, set `target` to the native
target from the table, such as `aarch64-apple-darwin`. Build a trusted
checkout. Packaging runs the newly built CLI to verify its version.

```sh
cargo build --locked --offline --release --bin pasco --target "$target"
python3 -I tools/package.py --target "$target" --version 0.2.1
```

Both files appear in `target/packages/`. Packaging uses a fixed file list,
permissions, timestamps and ownership. Rebuilding the binary with a
different toolchain or SDK can still change the archive digest.

## Upgrade policy

During the 0.x series pin the exact release in CI. Patch releases preserve
documented command invocations, exit meanings and versioned record formats.
Minor releases may change commands or defaults. An incompatible record
format gets a new schema identifier. Consumers should ignore additional
fields but block unfamiliar schemas, incomplete streams and unknown results.

Case IDs identify the approved contract, recipient and ordered input.
Suite membership, order and explanations may evolve. Commit the standalone
fixture to retain a regression across upgrades. Keep the previous binary
and approved policy available when trying a new release. Check the new
version against known passing and failing changes before updating any pin.
