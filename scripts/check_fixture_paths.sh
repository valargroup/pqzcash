#!/usr/bin/env bash
# Every module that the key check computes with must be in the path filter of the Fixtures
# workflow. The key check (`PQZcash/Hinoki/Fixtures/KeyCheck.lean`) runs only in that workflow's
# `verify` job, which the filter gates: a module that the filter misses can change without the
# key check running, and the `Fixtures CI` gate then reports a skipped job as a pass.
#
# This follows the `import PQZcash.…` lines from `KeyCheck.lean` through the repository's own
# modules, and fails if a file that it reaches matches no pattern of the filter. It reads text
# only: no Lean, no build.
set -euo pipefail

cd "$(dirname "$0")/.."

workflow=.github/workflows/fixtures.yml
root=PQZcash/Hinoki/Fixtures/KeyCheck.lean

# The patterns of the filter `fixtures:`: the quoted entries of its list, up to the next key.
patterns=$(awk '
  /^[[:space:]]*fixtures:[[:space:]]*$/ { inside = 1; next }
  inside && /^[[:space:]]*-[[:space:]]*\x27/ {
    line = $0
    sub(/^[[:space:]]*-[[:space:]]*\x27/, "", line)
    sub(/\x27[[:space:]]*$/, "", line)
    print line
    next
  }
  inside && /^[[:space:]]*$/ { next }
  inside { inside = 0 }
' "$workflow")

if [[ -z "$patterns" ]]; then
  echo "VIOLATION: no pattern read from the filter \`fixtures:\` of $workflow" >&2
  exit 1
fi

# The import closure of the key check, among the repository's own modules.
declare -A seen=()
queue=("$root")
while ((${#queue[@]})); do
  file=${queue[0]}
  queue=("${queue[@]:1}")
  [[ -n ${seen[$file]:-} ]] && continue
  if [[ ! -f $file ]]; then
    echo "VIOLATION: $file is imported from the key check's closure and does not exist" >&2
    exit 1
  fi
  seen[$file]=1
  while IFS= read -r module; do
    queue+=("${module//.//}.lean")
  done < <(sed -n -E 's/^(public[[:space:]]+)?import[[:space:]]+(PQZcash(\.[A-Za-z0-9_]+)+)[[:space:]]*$/\2/p' "$file")
done

# A pattern of the filter as an anchored regular expression: `**` is any path, `*` any name.
to_regex() {
  local p=$1
  p=${p//./\\.}
  p=${p//\*\*/__ANY__}
  p=${p//\*/[^/]*}
  p=${p//__ANY__/.*}
  printf '^%s$' "$p"
}

status=0
count=0
while IFS= read -r file; do
  count=$((count + 1))
  matched=0
  while IFS= read -r pattern; do
    if [[ $file =~ $(to_regex "$pattern") ]]; then
      matched=1
      break
    fi
  done <<< "$patterns"
  if ((matched == 0)); then
    echo "VIOLATION: $file is in the import closure of $root and in no pattern of the filter \`fixtures:\` of $workflow" >&2
    status=1
  fi
done < <(printf '%s\n' "${!seen[@]}" | sort)

if ((status == 0)); then
  echo "fixture paths: ${count} module(s) of the key check, all in the filter."
fi
exit $status
