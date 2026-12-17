import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

section
variable {w : LocalSeminorm k K} {T : K'} [IsLocalRing w.R] {ρ : ℝ} {hT : Transcendental K T} {hρ : 0 < ρ}

variable (w T hT hρ)

def gaussDenominators (hρ : 0 < ρ) : Submonoid (w.R)[X] where
  carrier := {Q | gaussNormResidue w ρ Q ≠ 0}
  one_mem' := gaussNormResidue_one_ne_zero
  mul_mem' {a b} ha hb := by
    show gaussNormResidue w ρ (a * b) ≠ 0
    rw [gaussNorm_mul hρ]; exact mul_ne_zero ha hb

noncomputable def evalToGaussPointRing : (w.R)[X] →+* gaussPointRing w T hT hρ :=
  (evalAtT w T).codRestrict (gaussPointRing w T hT hρ) (fun P => evalAtT_mem_gaussPointRing P)

variable {w T hT hρ}

theorem isLocalization_gaussPointRing :
    @IsLocalization _ _ (gaussDenominators w hρ) (gaussPointRing w T hT hρ) _ (evalToGaussPointRing w T hT hρ).toAlgebra := by
  letI := (evalToGaussPointRing w T hT hρ).toAlgebra
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · obtain ⟨Q, hQ⟩ := y
    refine isUnit_iff_exists_inv.2 ⟨⟨(evalAtT w T Q)⁻¹, ⟨1, Q, hQ, by rw [map_one, one_div]⟩⟩, ?_⟩
    apply Subtype.ext
    show evalAtT w T Q * (evalAtT w T Q)⁻¹ = 1
    exact mul_inv_cancel₀ (eval_ne_zero_of_gaussNorm_ne_zero hT hQ)
  · obtain ⟨x, P, Q, hQ, hx⟩ := z
    refine ⟨(P, ⟨Q, hQ⟩), ?_⟩
    apply Subtype.ext
    show x * evalAtT w T Q = evalAtT w T P
    rw [hx, div_mul_cancel₀ _ (eval_ne_zero_of_gaussNorm_ne_zero hT hQ)]
  · have h' : evalAtT w T x = evalAtT w T y := congrArg Subtype.val h
    rw [eval_injective hT h']
    exact ⟨1, rfl⟩

theorem isIntegrallyClosed_gaussPointRing [IsIntegrallyClosed w.R] : IsIntegrallyClosed (gaussPointRing w T hT hρ) := by
  letI := (evalToGaussPointRing w T hT hρ).toAlgebra
  haveI := isLocalization_gaussPointRing (w := w) (T := T) (hT := hT) (hρ := hρ)
  exact isIntegrallyClosed_of_isLocalization (R := (w.R)[X]) (gaussPointRing w T hT hρ) (gaussDenominators w hρ)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (ne_zero_of_gaussNorm_ne_zero hQ))

theorem exists_aeval_eq_evalAtT_div [IsFractionRing w.R K] (r : K[X]) :
    ∃ P : (w.R)[X], ∃ b : w.R, b ≠ 0 ∧ aeval T r = evalAtT w T P / evalAtT w T (C b) := by
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors w.R) r
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors w.R) r, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have hb0 : (b : K) ≠ 0 := by
    intro h; exact nonZeroDivisors.ne_zero hb (Subtype.val_injective h)
  rw [eval_eq_aeval, hP, eval_C, ← algebraMap_smul K b r, Polynomial.smul_eq_C_mul, map_mul, aeval_C]
  show aeval T r = algebraMap K K' (algebraMap w.R K b) * aeval T r / algebraMap K K' (b : K)
  rw [show algebraMap w.R K b = (b : K) from rfl, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).2 hb0)]

theorem isFractionRing_gaussPointRing [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤) :
    IsFractionRing (gaussPointRing w T hT hρ) K' := by
  haveI : FaithfulSMul (gaussPointRing w T hT hρ) K' := ⟨fun {a b} h => Subtype.ext (by simpa using h 1)⟩
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  have hz : z ∈ IntermediateField.adjoin K {T} := by rw [hTK]; exact IntermediateField.mem_top
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K z).1 hz
  obtain ⟨P₁, b₁, -, h₁⟩ := exists_aeval_eq_evalAtT_div (w := w) (T := T) r
  obtain ⟨P₂, b₂, -, h₂⟩ := exists_aeval_eq_evalAtT_div (w := w) (T := T) s
  refine ⟨⟨evalAtT w T (P₁ * C b₂), evalAtT_mem_gaussPointRing _⟩, ⟨evalAtT w T (C b₁ * P₂), evalAtT_mem_gaussPointRing _⟩, ?_⟩
  show aeval T r / aeval T s = evalAtT w T (P₁ * C b₂) / evalAtT w T (C b₁ * P₂)
  rw [h₁, h₂, div_div_div_eq, map_mul, map_mul]

theorem mem_gaussPointRing_of_isIntegral [IsIntegrallyClosed w.R] [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤) :
    ∀ x : K', IsIntegral (gaussPointRing w T hT hρ) x → x ∈ gaussPointRing w T hT hρ := by
  intro x hx
  haveI := isIntegrallyClosed_gaussPointRing (w := w) (T := T) (hT := hT) (hρ := hρ)
  haveI := isFractionRing_gaussPointRing (w := w) (T := T) (hT := hT) (hρ := hρ) hTK
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
