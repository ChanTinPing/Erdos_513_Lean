/- C60 regular-only graft. No new hypothesis; compile every inherited dependency. -/
module
public import Erdos513.Section12C3_0_C4_263_D293_1367_1734
public import Erdos513.Section12C3_0_C4_263_D0_1367_1734
public import Erdos513.Section9Coincident4IDHistoricalFinal
public import Erdos513.Section10DExactC60HigherResidualGraft

@[expose] public noncomputable section
open Filter Polynomial
namespace Erdos513
open Sec8 Sec8.FastD

theorem jsp000411_exact_value_c60_regular_graft : ExactValueClaim :=
  exactValueClaim_C3_0_C4_263_D293_1367_1734 coin4Historical263ID_checked
    ⟨dLowOriginalC60Zero, dHigherResidualC60Grafted⟩

#print axioms jsp000411_exact_value_c60_regular_graft

namespace FC513
attribute [local instance] canonicalAlgebra
theorem jsp000411_canonical_exact_attained_c60_regular_graft :
    ∃ p : ℝ×ℝ×ℝ, IsExactRoot p.1 p.2.1 p.2.2 ∧
      canonicalMaxTermConstant = (aStarAt p.1 p.2.1)⁻¹ ∧
      (Transcendental ℂ[X] (candidate p.1 p.2.1) ∧ Differentiable ℂ (candidate p.1 p.2.1)) ∧
      liminf (fun r : ℝ => canonicalRatio r (candidate p.1 p.2.1)) atTop =
        canonicalMaxTermConstant :=
  canonical_maximum_C3_0_C4_263_D293_1367_1734 coin4Historical263ID_checked
    ⟨dLowOriginalC60Zero, dHigherResidualC60Grafted⟩

#print axioms jsp000411_canonical_exact_attained_c60_regular_graft
end FC513
end Erdos513
