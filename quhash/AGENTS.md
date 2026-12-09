# Compiling the paper

Install a TeX distribution with `latexmk`, `pdflatex`, and `bibtex` available
on your `PATH`. The scripts run BibTeX as needed for `references.bib`.

Run the command for your platform from the repository root.

| Platform | Command |
| --- | --- |
| Linux (Bash) | `./compile.sh` |
| Windows (PowerShell) | `.\compile.ps1` |

Both commands write the PDF to `build/main.pdf`. The `build/` directory also
holds the intermediate LaTeX and BibTeX files.

# Checking the Lean proofs

The Lean project is in `lean/`, with its version pinned in
`lean/lean-toolchain`. Run `lake build` from `lean/`.
