#!/bin/sh
# Runs both programs and compares their output with output.txt.
cd "$(dirname "$0")" || exit 1
new=$(mktemp) || exit 1
trap 'rm -f "$new"' EXIT
{ python3 -I -B sections.py && python3 -I -B complexes.py; } > "$new" || { cat "$new"; exit 1; }
diff output.txt "$new" && echo "same as output.txt"
