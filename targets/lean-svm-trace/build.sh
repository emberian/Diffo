#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p vendor

# Export just the pinned model sources. Lake writes only inside this target.
model="${LEAN_SVM_DIR:-../../../lean-svm}"
pin=b3780e3da49655e275412826ab3afdefbda2ae26
if [[ ! -d vendor/lean-svm ]]; then
    tmp=$(mktemp -d vendor/model.XXXXXX)
    git -C "$model" archive "$pin" LeanSVM lakefile.toml lean-toolchain lake-manifest.json |
        tar -xf - -C "$tmp"
    mv "$tmp" vendor/lean-svm
fi

# The upstream instruction tests live in a sibling crate at the same Agave
# revision. Use Cargo's archive when present and verify the published bytes.
if [[ ! -d vendor/program-runtime ]]; then
    crate=solana-program-runtime-4.3.2.crate
    tmp=$(mktemp -d vendor/tests.XXXXXX)
    for file in "${CARGO_HOME:-$HOME/.cargo}"/registry/cache/*/"$crate"; do
        if [[ -f "$file" ]]; then cp "$file" "$tmp/$crate"; break; fi
    done
    if [[ ! -f "$tmp/$crate" ]]; then
        curl -fsSL "https://static.crates.io/crates/solana-program-runtime/$crate" -o "$tmp/$crate"
    fi
    echo "88c8bc45f8c07f5eb88dd0621e1ec4541accfaa33c0bdf03de40082e88ee5f49  $tmp/$crate" |
        shasum -a 256 -c -
    tar -xzf "$tmp/$crate" -C "$tmp"
    mv "$tmp/solana-program-runtime-4.3.2" vendor/program-runtime
fi

cargo build --release --locked --manifest-path rust-driver/Cargo.toml
(cd lean-adapter && lake build diffo-adapter)
