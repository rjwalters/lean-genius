# Shared by the build, cache priming, preflight and repair scripts.
# Each Lean release needs its own compiled modules and dependency checkout.
PROOFS_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_TOOLCHAIN="$(cat "$PROOFS_DIR/lean-toolchain")"
LEAN_TAG="${LEAN_TOOLCHAIN##*:}"
IMAGE="lean4-arm64:${LEAN_TAG}"
CACHE_VOLUME="lean-mathlib-cache-${LEAN_TAG}"
PACKAGES_VOLUME="lean-mathlib-packages-${LEAN_TAG}"
