#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
exec latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
