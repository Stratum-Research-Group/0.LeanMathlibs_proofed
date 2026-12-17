import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
import Desingularization.SemistableReduction.LocalMonomialization.MonomialCharts
import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerTriangularMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames IntermediateField Polynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {N Ω k : Type u} [NormedField N] [NormedField Ω] [IsUltrametricDist Ω] [Field k]
  [Algebra k Ω]

lemma norm_sub_conjugate_le_max (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (E : IntermediateField k Ω)
    (hE : Desingularization.SemistableReduction.LocalMonomialization.IsConjugateIsometric (NormedField.valuation (K := Ω)) E) (f : N →+* Ω)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (K : Subfield N) (hKE : ∀ x ∈ K, f x ∈ E) (a : N) {r : ℝ}
    (hP : ForallIsometricPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r)) (τ τ' : Ω) (hτ : IsIntegral E τ)
    (hτ' : aeval τ' (minpoly E τ) = 0) : ‖f a - τ'‖ ≤ max r ‖f a - τ‖ := by
  set L := E⟮τ⟯ with hL
  set pb := adjoin.powerBasis hτ with hpb
  have hgen : aeval τ' (minpoly E pb.gen) = 0 := by
    rw [hpb, adjoin.powerBasis, minpoly_gen]; exact hτ'
  set σ : L →ₐ[E] Ω := pb.lift τ' hgen with hσ
  have hfin : FiniteDimensional E L := adjoin.finiteDimensional hτ
  have hiso : ∀ x : L, ‖σ x‖ = ‖x‖ := by
    intro x
    have hx : IsIntegral E x := Algebra.IsIntegral.isIntegral x
    have hx' : IsIntegral E (x : Ω) := hx.algebraMap (B := Ω)
    have hroot : aeval (σ x) (minpoly E (x : Ω)) = 0 := by
      rw [show (x : Ω) = algebraMap L Ω x from rfl,
        minpoly.algebraMap_eq (algebraMap L Ω).injective x, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    have := hE (x : Ω) (σ x) hx' hroot
    rw [NormedField.valuation_apply, NormedField.valuation_apply] at this
    exact congrArg NNReal.toReal this
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomm⟩ :=
    hAm L Ω Ω (L.val : L →+* Ω) (σ : L →+* Ω) (fun x => ⟨rfl, hiso x⟩)
  have hev : ∀ y : L, f₁ (y : Ω) = f₂ (σ y) := fun y => by
    have := congrArg (fun g : L →+* S => g y) hcomm
    simpa using this
  have hK : ∀ x ∈ K, (f₁.comp f) x = (f₂.comp f) x := by
    intro x hx
    have := hev (algebraMap E L ⟨f x, hKE x hx⟩)
    rw [AlgHom.commutes] at this
    simpa using this
  have hττ : f₁ τ = f₂ τ' := by
    have := hev pb.gen
    rw [hσ, PowerBasis.lift_gen] at this
    simpa [hpb, adjoin.powerBasis] using this
  have h := hP S (f₁.comp f) (f₂.comp f) (fun x => ⟨by simp [hf₁, hf], by simp [hf₂, hf]⟩) hK
  simp only [RingHom.comp_apply] at h
  have e : f₂ (f a - τ') = (f₂ (f a) - f₁ (f a)) + f₁ (f a - τ) := by
    rw [map_sub, map_sub, hττ]; ring
  rw [← hf₂ (f a - τ'), e, ← hf₁ (f a - τ)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ le_rfl)
  rw [norm_sub_rev]; exact h

end

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
