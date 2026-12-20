#!/usr/bin/env bash
set -euo pipefail

TARGET_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
VENDOR_DIR="${TARGET_DIR}/vendor"
mkdir -p "${VENDOR_DIR}"

# 1. Stage read-only symlink farm for lean-svm (never mutating the source checkout)
DEFAULT_LEAN_SVM="$(cd "${TARGET_DIR}/../../.." && pwd)/lean-svm"
LEAN_SVM_SRC="${LEAN_SVM_DIR:-${DEFAULT_LEAN_SVM}}"
if [[ ! -d "${LEAN_SVM_SRC}/LeanSVM" ]]; then
  echo "error: LEAN_SVM_DIR (${LEAN_SVM_SRC}) does not contain LeanSVM/" >&2
  echo "Set LEAN_SVM_DIR=/path/to/lean-svm or clone lean-svm next to Diffo." >&2
  exit 1
fi
LEAN_SVM_SRC="$(cd "${LEAN_SVM_SRC}" && pwd)"

mkdir -p "${VENDOR_DIR}/lean-svm"
for entry in LeanSVM lakefile.toml lean-toolchain lake-manifest.json; do
  if [[ -e "${LEAN_SVM_SRC}/${entry}" ]]; then
    ln -sfn "${LEAN_SVM_SRC}/${entry}" "${VENDOR_DIR}/lean-svm/${entry}"
  fi
done

# Seed warm .olean cache via copy-on-write if available (never writes back to LEAN_SVM_SRC)
if [[ -d "${LEAN_SVM_SRC}/.lake/build" && ! -d "${VENDOR_DIR}/lean-svm/.lake/build" ]]; then
  mkdir -p "${VENDOR_DIR}/lean-svm/.lake"
  cp -cR "${LEAN_SVM_SRC}/.lake/build" "${VENDOR_DIR}/lean-svm/.lake/build" 2>/dev/null \
    || cp -R "${LEAN_SVM_SRC}/.lake/build" "${VENDOR_DIR}/lean-svm/.lake/build"
fi

# 2. Stage read-only checkout link for solana-sbpf 0.23.0 (for upstream test citations)
CARGO_ROOT="${CARGO_HOME:-${HOME}/.cargo}"
if [[ -n "${SOLANA_SBPF_DIR:-}" ]]; then
  SBPF_SRC="${SOLANA_SBPF_DIR}"
else
  SBPF_SRC="$(ls -d "${CARGO_ROOT}"/registry/src/*/solana-sbpf-0.23.0 2>/dev/null | head -n 1 || true)"
fi
if [[ -n "${SBPF_SRC}" && -d "${SBPF_SRC}" ]]; then
  ln -sfn "${SBPF_SRC}" "${VENDOR_DIR}/solana-sbpf"
fi

# 3. Build Rust solana-sbpf 0.23.0 driver (offline-first when cache is warm)
echo "[1/3] Building Rust solana-sbpf-0.23.0 driver..."
(
  cd "${TARGET_DIR}/rust-driver"
  cargo build --release --offline 2>/dev/null || cargo build --release
)

# 4. Build Lean 4.36.0 adapter + native in-binary MutateGen & AutoClassify
echo "[2/3] Building Lean v4.36.0 adapter..."
(
  cd "${TARGET_DIR}/lean-adapter"
  lake build diffo-adapter
)

# 5. Refresh planted-errors.json from Diffo.MutateGen's compiled dispatch table
echo "[3/3] Emitting zero-rebuild planted-errors.json manifest..."
"${TARGET_DIR}/lean-adapter/.lake/build/bin/diffo-adapter" --emit-planted > "${TARGET_DIR}/planted-errors.json"
echo "Done."
