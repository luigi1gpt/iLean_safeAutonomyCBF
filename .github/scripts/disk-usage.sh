#!/usr/bin/env bash
# Keep each sample in the job log, then collect the whole table in the run summary.
set -euo pipefail
size_mib() {
  if [[ -d "$1" ]]; then
    du -sm -- "$1" | cut -f1
  else
    echo 0
  fi
}

df -h .
printf '| %s | %s | %s | %s | %s | %s | %s |\n' \
  "$1" "$(df -BM --output=avail . | tail -1 | tr -dc '0-9')" \
  "$(size_mib "$HOME/.elan")" "$(size_mib "$RUNNER_TEMP/mathlib-cache")" \
  "$(size_mib .lake/packages)" "$(size_mib .lake/build)" \
  "$(size_mib integration/Downstream/.lake)" | tee -a "$RUNNER_TEMP/lean-disk.md"
