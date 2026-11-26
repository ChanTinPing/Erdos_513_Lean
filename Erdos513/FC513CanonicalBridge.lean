/- Equivalent to the pinned FC #513 optimization constant without using its `sorry` answer. -/
module
public import Erdos513.Statement
public import Erdos513.FC513Algebraic
import Mathlib.Tactic.Push

@[expose] public noncomputable section
open Filter Set Metric Polynomial
open scoped Nat Real

namespace Erdos513.FC513

attribute [local instance] canonicalAlgebra

/-- Source expression in FormalConjectures/ErdosProblems/513.lean at d15c47a642…. -/
def canonicalRatio (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (⨆ n, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖) / (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖)

/-- The FC optimization constant `51a`, using its actual polynomial-function algebra. -/
def canonicalMaxTermConstant : ℝ :=
  ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    liminf (fun r : ℝ => canonicalRatio r f) atTop

theorem canonicalEntire_iff (f : ℂ→ℂ) :
    (Transcendental ℂ[X] f ∧ Differentiable ℂ f) ↔ IsTranscendentalEntire f := by
  constructor
  · rintro ⟨ht,hf⟩
    exact ⟨hf,(transcendental_iff_nonpolynomial_entire hf).mp ht⟩
  · rintro ⟨hf,hn⟩
    exact ⟨(transcendental_iff_nonpolynomial_entire hf).mpr hn,hf⟩

private theorem canonicalSphere_eq (f : ℂ → ℂ) (r : ℝ) :
    (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖)=maxModulus f r := by
  change sSup (Set.range (fun z : {z : ℂ // ‖z‖ = r} => ‖f z‖)) =
    sSup ((fun z => ‖f z‖) '' sphere (0:ℂ) r)
  congr 1
  ext x
  constructor
  · rintro ⟨⟨z,hz⟩,rfl⟩
    refine ⟨z,?_,rfl⟩
    simp [hz]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,?_⟩,rfl⟩
    simpa [Metric.mem_sphere,dist_zero_right] using hz

private theorem canonicalTerm_eq (f : ℂ→ℂ) {r : ℝ} (hr : 0≤r) :
    (⨆ n, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖)=maxTerm f r := by
  unfold maxTerm
  congr 1
  funext n
  simp only [taylorCoeff,div_eq_mul_inv,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,
    Complex.ofReal_inv,Complex.ofReal_natCast]

theorem canonicalRatio_eq (f : ℂ→ℂ) {r : ℝ} (hr : 0≤r) :
    canonicalRatio r f=maxTerm f r/maxModulus f r := by
  unfold canonicalRatio
  rw [canonicalTerm_eq f hr,canonicalSphere_eq]

theorem canonicalBeta_eq (f : ℂ→ℂ) :
    liminf (fun r : ℝ => canonicalRatio r f) atTop = beta f := by
  unfold beta
  apply Filter.liminf_congr
  exact (eventually_ge_atTop (0:ℝ)).mono (fun _ hr => canonicalRatio_eq f hr)

theorem canonicalMaxTermConstant_eq :
    canonicalMaxTermConstant = B := by
  unfold canonicalMaxTermConstant B
  simp_rw [canonicalBeta_eq]
  change sSup (Set.range (fun f : {f : ℂ→ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f} => beta f.1)) =
    sSup (Set.range (fun f : {f : ℂ→ℂ // IsTranscendentalEntire f} => beta f.1))
  congr 1
  ext y
  constructor
  · rintro ⟨⟨f,hf⟩,rfl⟩
    exact ⟨⟨f,(canonicalEntire_iff f).mp hf⟩,rfl⟩
  · rintro ⟨⟨f,hf⟩,rfl⟩
    exact ⟨⟨f,(canonicalEntire_iff f).mpr hf⟩,rfl⟩

/-- If the private sharp-value theorem is established, it resolves the actual FC optimization quantity
and supplies an admissible extremizer, without importing or using FC's placeholder answer. -/
theorem canonical_maximum_of_exact (h : ExactValueClaim) :
    ∃ p : ℝ×ℝ×ℝ, IsExactRoot p.1 p.2.1 p.2.2 ∧
      canonicalMaxTermConstant = (aStarAt p.1 p.2.1)⁻¹ ∧
      (Transcendental ℂ[X] (candidate p.1 p.2.1) ∧ Differentiable ℂ (candidate p.1 p.2.1)) ∧
      liminf (fun r : ℝ => canonicalRatio r (candidate p.1 p.2.1)) atTop = canonicalMaxTermConstant := by
  obtain ⟨p,hp,_hu,_hlo,_hhi,hB,hF,hAttains⟩ := h
  refine ⟨p,hp,canonicalMaxTermConstant_eq.trans hB,(canonicalEntire_iff _).mpr hF,?_⟩
  rw [canonicalBeta_eq,canonicalMaxTermConstant_eq,hAttains]

#print axioms canonicalMaxTermConstant_eq
#print axioms canonical_maximum_of_exact

end Erdos513.FC513
