module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Exact target for JSP-000411 / Erdős Problem 513

The starting definitions follow Tejasvi Singh Tomar's Apache-2.0 Mt51a/Statement.lean
at 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.

The maximum term and the maximum modulus agree with the paper at every positive
radius. In particular, do not interchange the supremum over functions and
the lower limit over radii. This file defines the claim, not its proof.
-/

@[expose] public section

open Filter Metric

namespace Erdos513

/-- The Taylor coefficient at the origin, with factorial normalization. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

/-- The supremum of the absolute values of the individual series terms at \(r>0\). -/
noncomputable def maxTerm (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ k : ℕ, ‖taylorCoeff f k‖ * r ^ k

/-- The supremum of \(\lvert f(z)\rvert\) on the circle of radius \(r\). -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r)

/-- Entire and not given by a complex polynomial. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ p : Polynomial ℂ, ∃ z, f z ≠ p.eval z

noncomputable def beta (f : ℂ → ℂ) : ℝ :=
  liminf (fun r : ℝ => maxTerm f r / maxModulus f r) atTop

/-- The constant asked for by Erdős Problem 513. -/
noncomputable def B : ℝ :=
  ⨆ f : {f : ℂ → ℂ // IsTranscendentalEntire f}, beta f.1

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

noncomputable def thetaPhase (t : ℝ) : ℂ :=
  (((t ^ 2 - 1 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)

/-- Polynomial recurrence in Theorem 1.1 of Hexagon 2611.00583v1. -/
noncomputable def thetaS (y : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 4 * y - 3
  | n + 2 => (4 * y - 2) * thetaS y (n + 1) - thetaS y n

noncomputable def thetaR (q t y : ℝ) : ℝ :=
  4 * y * ‖∑' n : ℕ, ((q : ℂ) * thetaPhase t) ^ tri n * (thetaS y n : ℂ)‖ ^ 2

/-- Box (1.2); all finite decimals below are exact rational endpoints. -/
def InRootBox (q t y : ℝ) : Prop :=
  28010 / 100000 ≤ q ∧ q ≤ 28040 / 100000 ∧
  43450 / 100000 ≤ t ∧ t ≤ 43472 / 100000 ∧
  633 / 1000 ≤ y ∧ y ≤ 643 / 1000

/-- The three first-order equations (1.1) and the prescribed root-localization box. -/
def IsExactRoot (q t y : ℝ) : Prop :=
  InRootBox q t y ∧
  deriv (thetaR q t) y = 0 ∧
  thetaR q t 1 = thetaR q t y ∧
  deriv (fun q' => thetaR q' t 1) q * deriv (fun t' => thetaR q t' y) t =
    deriv (fun t' => thetaR q t' 1) t * deriv (fun q' => thetaR q' t y) q

noncomputable def aStarAt (q t : ℝ) : ℝ := Real.sqrt (thetaR q t 1)

/-- The He–Tang extremizer asserted by the source. -/
noncomputable def candidate (q t : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((q : ℂ) ^ tri n) * thetaPhase t ^ (n * (n - 1) / 2) * z ^ n

/-- The exact value claim, enclosure, and attainment by the explicit candidate. -/
def ExactValueClaim : Prop :=
  ∃ p : ℝ × ℝ × ℝ,
    IsExactRoot p.1 p.2.1 p.2.2 ∧
    (∀ p' : ℝ × ℝ × ℝ, IsExactRoot p'.1 p'.2.1 p'.2.2 → p' = p) ∧
    (let a := aStarAt p.1 p.2.1
     170917142 / 100000000 < a ∧ a < 170917143 / 100000000 ∧
     B = a⁻¹ ∧ IsTranscendentalEntire (candidate p.1 p.2.1) ∧
     beta (candidate p.1 p.2.1) = B)

end Erdos513
