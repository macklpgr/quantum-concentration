#!/bin/sh
# Rebuild the PDF from the TeX inputs in a fresh directory.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/prime-copies-tex.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp paper/*.tex "$work/"
(
    cd "$work"
    export TZ=UTC SOURCE_DATE_EPOCH=1797379200 TEXMFHOME="$PWD/empty" TEXINPUTS=.:
    for pass in 1 2 3
    do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > run.txt || {
            tail -50 run.txt
            exit 1
        }
    done
    if grep -Ei 'LaTeX Warning|Package .* Warning|undefined|multiply defined|Rerun to|Overfull|Missing character' main.log
    then
        exit 1
    fi
    tail -2 run.txt
)
cp "$work/main.pdf" paper/main.pdf
