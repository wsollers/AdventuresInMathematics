#!/usr/bin/env bash
# Run from notes/. Compose mounts /output for the PDFs.
set -euo pipefail
shopt -s nullglob
output=${1:-/output}

roots=()
for folder in volume-i/*/; do
  # Ignore empty directories left by old checkouts.
  files=("$folder"*)
  (( ${#files[@]} )) || continue
  for root in "${folder}index.tex" "${folder}associated-theorems/index.tex"; do
    if [[ ! -f $root ]]; then
      echo "Missing book root: $root" >&2
      exit 1
    fi
    roots+=("$root")
  done
done
if (( ${#roots[@]} == 0 )); then
  echo "No Foundations books found." >&2
  exit 1
fi

lualatex --version | sed -n '1p'
latexmk -v
scratch=$(mktemp -d)
for root in "${roots[@]}"; do
  # Give each index.tex a unique PDF name based on its path.
  job=${root%/index.tex}
  job=${job//\//-}
  echo "Building $job"
  # imakeidx uses the same tech.idx and dep.idx names in every book.
  dir="$scratch/$job"
  mkdir "$dir"
  if ! latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error \
      -jobname="$job" -outdir="$dir" "$root" >"$dir/build.txt" 2>&1; then
    tail -n 80 "$dir/build.txt" >&2
    exit 1
  fi
  if grep -E 'Missing character:|There were undefined (references|citations)|There were multiply-defined labels' "$dir/$job.log"; then
    echo "Check glyphs, references or citations in $root." >&2
    exit 1
  fi
  pdf="$dir/$job.pdf"
  grep -aq '^%PDF-' "$pdf"
  tail -c 2048 "$pdf" | grep -aq '%%EOF'
done

# Leave the last successful set in place if compilation fails.
mkdir -p "$output"
cp "$scratch"/*/*.pdf "$output/"
echo "Built ${#roots[@]} Foundations documents."
