param(
    [string] $Lake = 'lake',
    [switch] $FindingsOnly
)

$ErrorActionPreference = 'Stop'
$repo = Split-Path -Parent $PSScriptRoot

Push-Location $PSScriptRoot
try {
    Write-Output 'JPX verification'
    Write-Output '  [1/4] Build Lean models'
    & $Lake build
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Write-Output '  [2/4] Generate Lean fixtures'
    & $Lake env lean --run Fixtures.lean .lake/fixtures.tsv
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Write-Output '  [3/4] Compile JPX and the Java probes'
    $probeClasses = Join-Path $PSScriptRoot '.lake/java'
    New-Item -ItemType Directory -Force -Path $probeClasses | Out-Null
    $sourceDirectory = Join-Path $repo 'jpx/src/main/java/io'
    $sources = Get-ChildItem -LiteralPath $sourceDirectory -Recurse -Filter '*.java'
    $probes = Get-ChildItem -LiteralPath $PSScriptRoot -Filter '*.java'
    & javac -encoding UTF-8 -d $probeClasses $sources.FullName $probes.FullName
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Push-Location $repo
    try {
        Write-Output '  [4/4] Check JPX and report known discrepancies'
        $probeArgs = @(Join-Path $PSScriptRoot '.lake/fixtures.tsv')
        if ($FindingsOnly) { $probeArgs += '--findings-only' }
        & java -classpath $probeClasses JpxVerification @probeArgs
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    } finally {
        Pop-Location
    }
} finally {
    Pop-Location
}
