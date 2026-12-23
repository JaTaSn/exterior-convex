#!/usr/bin/env sh
# Produce the arXiv upload tarball from this folder: the .tex alone (pdfLaTeX, bibliography inlined).
set -eu
cd "$(dirname "$0")"
out=../arxiv-submission.tar.gz
tar czf "$out" maclaurin-simplex-faces_arxiv.tex
echo "wrote $out"
tar tzf "$out"
