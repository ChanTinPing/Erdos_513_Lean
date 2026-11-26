# Erdős Problem #513 in Lean

This repository contains the complete Lean formalization of Theorem 1.1 of
Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer's [*The sharp
constant in the Erdős maximum-term problem*](https://hexagonmath.org/2611.00583v1)
(Hexagon 2611.00583v1). It answers [Erdős Problem #513](https://www.erdosproblems.com/513),
cataloged as JSP‑000411. Chan Tin Ping maintains the formalization, developed
with AI assistance. See [third-party notices](THIRD-PARTY-NOTICES.md).

## Original statement and proof

For a transcendental entire function $f(z)=\sum_{n\geq 0}a_n z^n$, let
$\mu(r,f)=\max_{n\geq 0}|a_n|r^n$ and $M(r,f)=\max_{|z|=r}|f(z)|$.
The problem asks for $B=\sup_f\liminf_{r\to\infty}\mu(r,f)/M(r,f)$, where
the supremum ranges over all transcendental entire functions. The proof gives
$B=1/A_*$, with $1.70917142<A_*<1.70917143$, and proves attainment by
the explicit He–Tang function. It proves existence and uniqueness for the
three equations in the box of Theorem 1.1, which define $A_*$ exactly.

- [`Erdos513.jsp000411_exact_value_c60_regular_graft`](Erdos513/Section12JSP000411ExactAttainedC60RegularGraft.lean)
  proves [`Erdos513.ExactValueClaim`](Erdos513/Statement.lean), including the
  sharp universal bound, the root characterization and attainment.
- [`Erdos513.FC513.jsp000411_canonical_exact_attained_c60_regular_graft`](Erdos513/Section12JSP000411ExactAttainedC60RegularGraft.lean)
  gives the sharp value and the attaining function in the
  [Formal Conjectures formulation](Erdos513/FC513CanonicalBridge.lean).
- The Taylor coefficient in Lean is the iterated complex derivative at zero
  divided by the factorial. At each positive radius the suprema defining the
  two maxima are attained, and the maximum modulus is positive. The order
  of the function supremum and the radius liminf is the same as in the
  original problem.

The proof follows the preprint's theta minimax and universal upper-bound
reductions. It uses a [two-variable certificate with 25 leaves](Erdos513/Section6DualCheck.lean)
for the numerical part of Section 6 in place of the paper's six-variable
Gram cover with 573,875 terminal leaves. The Lean proof also
groups and shares exact finite comparison certificates for the upper bound.
The certificate checks and the analytic steps that use them are proved in
Lean. The final theorem has no hypotheses.

## Verification

The [November 26, 2026 replay receipt](verification/C60-LEAN-RESULT.json)
records 66,667 of 66,667 modules checked and zero failures. The Windows run
used Lean 4.35.0-rc3 and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.
The [terminal log](verification/C60-TERMINAL.log) and the
[direct endpoint check](verification/C60-ENDPOINT-SCOPE.log) report
`propext`, `Classical.choice`, and `Quot.sound` for both target declarations.
The [release archive](https://github.com/ChanTinPing/Erdos_513_Lean/releases/download/jsp-000411-verified/c60-compatible-git-source.tar.xz)
matches the archive SHA-256 and recursive Lean source key in the replay
receipt. The individual `.lean` files linked above are extracted from that
archive for review. The replay compiles the complete archive graph.

Install Elan, Git, Python 3 and `tar` with xz support. From a fresh clone,
run the following from the repository root in PowerShell. Use short
absolute paths on Windows. Choose new directories for a cold replay and
reuse the same directories to resume one.

```powershell
$source = 'C:\work\jsp411-src'
$output = 'C:\work\jsp411-out'
New-Item -ItemType Directory -Force $source | Out-Null
$archive = 'verification/c60-compatible-git-source.tar.xz'
Invoke-WebRequest 'https://github.com/ChanTinPing/Erdos_513_Lean/releases/download/jsp-000411-verified/c60-compatible-git-source.tar.xz' -OutFile $archive
$expected = (Get-Content -Raw 'verification/SOURCE-RECEIPT.json' | ConvertFrom-Json).archive_sha256
if ((Get-FileHash $archive -Algorithm SHA256).Hash -ne $expected) { throw 'Source archive hash mismatch' }
tar -xf $archive -C $source
if ($LASTEXITCODE -ne 0) { throw 'Archive extraction failed' }
$targets = Get-Content (Join-Path $source 'MATHLIB-TARGETS.txt')
lake exe cache get @targets
if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache setup failed' }
$lean = elan which lean
lake env python -X utf8 -B -u scripts/replay_c60.py (Join-Path $source 'SELECTION.json') --output $output --lean $lean --jobs 1
if ($LASTEXITCODE -ne 0) { throw 'Lean replay failed' }
python -X utf8 -B scripts/record_c60_result.py $output verification
```

The [replay script](scripts/replay_c60.py) checks source and dependency
hashes, compiles each module, and keeps resumable receipts. Increase `--jobs`
only on a machine with enough memory for several Lean processes. The replay
was run on a machine with more than 2 GiB. Both target declarations are
audited by `#print axioms` in the terminal file. The result recorder checks
the exact archive, compiler pin, terminal hashes, and axiom output.
