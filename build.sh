#!/bin/sh
# Type-check the envelope files against a checkout of anthropics/formal-math (its `lattices`
# package), with the package's own strictness (warnings are errors).
#
#   LATTICES=/path/to/formal-math/lattices sh build.sh
#
# The checkout must be built once there:
#   lake build CryptoConsistency.Theorems.Classes CryptoConsistency.Models.Circuits Crypto.Asm.Lift \
#     CryptoConsistency.MachineToTuring.Programs
set -e
LATTICES=${LATTICES:-/Volumes/SSD990-2/research-kb-sources/formal-math/lattices}
here=$(cd "$(dirname "$0")" && pwd)
cd "$LATTICES"
for f in BqpLandscape AmpArith PathSum AmpPath AmpBound AmpProb Target AmpPathCheck SimToy SimChain SimArith SimSigned SimParts SimScale SimBool SimNonneg SimNonnegCode SimHalfTest SimAlign SimScaleList SimAddList SimAddAmp PathDfs SimAccum SimMulAmp SimGateTable SimPick SimRom SimAgree SimFlags SimDiff SimDiffLoop SimEntry SimEntryCode SimEntryBridge SimEntryAddr SimEntryRead SimEntryLookup SimPickBoth; do
  LEAN_PATH="$here" lake env lean -R "$here" -DautoImplicit=false -DwarningAsError=true \
    -o "$here/$f.olean" "$here/$f.lean" > "$here/$f.out" 2>&1
  echo "ok $f: $(grep -c 'error\|warning' "$here/$f.out") issues, $(grep -c sorryAx "$here/$f.out") sorryAx"
done

# ECDLP / HECDLP direction (genus 1..5 hyperelliptic-curve DLP).
# Doc-only / typed-ledger / real-proven secp256k1 facts; depends on
# no other module in this repo and uses no Mathlib4 imports.
for f in ECDLP_Prime ECDLP_CDH ECDLP_DDH ECDLP_Formalize ECDLP_CurveInstances HECDLP HECDLP_Cover; do
  LEAN_PATH="$here" lake env lean -R "$here" -DautoImplicit=false -DwarningAsError=true \
    -o "$here/$f.olean" "$here/$f.lean" > "$here/$f.out" 2>&1
  echo "ok $f: $(grep -c 'error\|warning' "$here/$f.out") issues, $(grep -c sorryAx "$here/$f.out") sorryAx"
done
