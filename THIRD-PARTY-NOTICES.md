# Third-party sources

- The mathematical result is Theorem 1.1 of Will Howe, Grant Huffman, Jensen
  Kohlmeyer, and Liam Kruer, [*The sharp constant in the Erdős maximum-term
  problem*](https://hexagonmath.org/2611.00583v1), Hexagon 2611.00583v1, CC BY
  4.0. The finite comparison data and procedures are represented here as Lean
  certificates. See the README for the main certificate changes.
- The starting definitions and exposed-index development adapt Tejasvi Singh
  Tomar's [maximum-term-bound, `lean/Mt51a`](https://github.com/tejasvi/maximum-term-bound/tree/2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1/lean/Mt51a),
  including the statement and maximum-term event machinery. The adapted
  definitions and proofs are in the `Erdos513` namespace and are used to prove
  the sharp bound. The upstream [Apache 2.0 license](third-party/Apache-2.0.txt)
  applies to the upstream material.
- The alternative statement adapts the formulation of Erdős #513 by the
  [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures/blob/197f7f8dcc457f556754f826389d2ec7a0d85b92/FormalConjectures/ErdosProblems/513.lean),
  Copyright 2025 The Formal Conjectures Authors, Apache 2.0. The bridge here
  proves equivalence using Mathlib and supplies an exact answer and extremizer.
- Lean and Mathlib are external dependencies. Their versions are recorded in
  `lean-toolchain` and `lake-manifest.json`.
