#!/usr/bin/env bash
# Reproduce in a fresh checkout. Use --comparator on a host supporting Lake's sandbox.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version | grep -F 'version 4.35.0'
if [[ "${SKIP_CACHE:-0}" != 1 ]]; then
  mapfile -t targets < mathimports
  lake exe cache get "${targets[@]}"
fi
mapfile -t names < modules
lake build "${names[@]}" Challenge
lake env lean CheckIntegration.lean > current-integration.log
python3 audit.py CheckIntegration.lean current-integration.log
lake env lean own/Audit.lean > current-own.log
python3 audit.py own/Audit.lean current-own.log
lake env leanchecker --verbose SegmentComplete ExplicitWidth Root
lake env leanchecker --verbose WeightedExponent WeightedTime WeightedLift WeightedMachine WeightedPTAS WeightedComplete WeightedRational
lake env leanchecker --verbose Lax610153.BitStacks Lax610153.BitDecoder Lax610153Proofs.InterpreterSpec Lax610153Proofs.DecoderSpec
if [[ "${1:-}" == --comparator ]]; then
  lake comparator
fi
