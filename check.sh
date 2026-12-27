#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/ssowf.XXXXXXXX")
trap 'rm -r "$work"' EXIT
bin=$(lean --print-prefix)/bin
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
patch="$PWD/third_party/Secrets-mathlib.patch"
upstream=.lake/packages/Secrets
if ! git -C "$upstream" apply --reverse --check "$patch" 2>/dev/null; then
  git -C "$upstream" apply "$patch"
fi
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env "$bin/leanchecker" SSOWF
echo "Lean module replay passed."
mapfile -t names < <(awk '$1 == "#print" && $2 == "axioms" {print $3}' Audit.lean)
lake env "$bin/leanexport" SSOWF -- "${names[@]}" > "$work/main.ndjson"
"$bin/leanchecker" --from-export "$work/main.ndjson"
"$bin/con-ron" --verified --jobs="$LEAN_NUM_THREADS" "$work/main.ndjson"
cat > "$work/check.json" <<EOF_CONFIG
{
  "use_stdin": true,
  "num_threads": $LEAN_NUM_THREADS,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF_CONFIG
"$bin/nanoda_bin" "$work/check.json" < "$work/main.ndjson"
