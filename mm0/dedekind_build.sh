#!/usr/bin/env bash
# 🚀 Build MMB binary certificates from both MM1 (mm0-rs) and Aufbau (abc),
# and verify both sets of certificates against MM0 specifications using
# both mm0-zig and mm0-c!
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

echo "============================================================"
echo "🏗️  MM0/MM1 + Aufbau End-to-End Build & Verification Pipeline"
echo "============================================================"

for tool in mm0-rs abc mm0-zig mm0-c; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "❌ Error: '$tool' binary not found in PATH." >&2
    exit 1
  fi
done

TARGETS=(
  "dedekind_common"
  "dedekind_fol"
  "dedekind_sol"
)

for name in "${TARGETS[@]}"; do
  mm0="${name}.mm0"
  mm1="${name}.mm1"
  auf="${name}.auf"

  mmb_mm1="${name}_mm1.mmb"
  join_mm1="/tmp/${name}_mm1_join.mm0"

  mmb_auf="${name}_auf.mmb"
  join_auf="/tmp/${name}_auf_join.mm0"

  echo ""
  echo "------------------------------------------------------------"
  echo "📦 Target: $name"
  echo "------------------------------------------------------------"

  echo ">>> [MM1 1/4] Joining MM0 specification: $mm0 -> $join_mm1"
  mm0-rs join "$mm0" "$join_mm1"

  echo ">>> [MM1 2/4] Compiling binary proof certificate: $mm1 -> $mmb_mm1"
  mm0-rs compile -W "$mm1" "$mmb_mm1"

  echo ">>> [MM1 3/4] Verifying certificate ($mmb_mm1) with mm0-zig..."
  mm0-zig "$mmb_mm1" < "$join_mm1"

  echo ">>> [MM1 4/4] Verifying certificate ($mmb_mm1) with mm0-c..."
  mm0-c "$mmb_mm1" < "$join_mm1"

  echo "✅ $name (MM1): verified by both mm0-zig and mm0-c!"

  echo ">>> [AUF 1/4] Joining MM0 specification: $mm0 -> $join_auf"
  abc join "$mm0" > "$join_auf"

  echo ">>> [AUF 2/4] Compiling binary proof certificate: $mm0 + $auf -> $mmb_auf"
  abc compile "$mm0" "$auf" "$mmb_auf"

  echo ">>> [AUF 3/4] Verifying certificate ($mmb_auf) with mm0-zig..."
  mm0-zig "$mmb_auf" < "$join_auf"

  echo ">>> [AUF 4/4] Verifying certificate ($mmb_auf) with mm0-c..."
  mm0-c "$mmb_auf" < "$join_auf"

  echo "✅ $name (AUF): verified by both mm0-zig and mm0-c!"
done

echo ""
echo "============================================================"
echo "🎉 ALL MM1 & AUF PROOFS VERIFIED BY MM0-ZIG AND MM0-C! 🎉"
ls -lh dedekind_*.mmb
echo "============================================================"
