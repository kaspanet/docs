$ErrorActionPreference = 'Stop'

Push-Location -LiteralPath $PSScriptRoot
try {
    & latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
    exit $LASTEXITCODE
} finally {
    Pop-Location
}
