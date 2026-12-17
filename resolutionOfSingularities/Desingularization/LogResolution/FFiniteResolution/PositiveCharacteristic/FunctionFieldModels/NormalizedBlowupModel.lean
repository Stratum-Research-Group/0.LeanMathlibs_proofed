import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IdealGermsAndPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace NormalizedBlowupModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_normalization_blowup_model (hExistsBlowupModel : ExistsBlowupModel k) (hNormalizationModel : ExistsNormalizationModel k) (hCC : IsCompatibleComp k) (hPL : ModelPointIsLocal k)
    (hDU : ModelPointDominatedUnique k) {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (hI : I ≠ ⊥)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x) ∧ IsIntegrallyClosed (M.stalkSubalgebra x)) :
    ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
      IsProper f ∧ IsCompatible M M' f ∧ IsIso (f ∣_ V) ∧ M'.space = normalization (blowup M.space (M.idealOfSheaf I)) ∧
      (∀ x', Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧ (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) ∧
      (∀ x', IsPrincipalAt (pullback M.space (M.idealOfSheaf I)) (M'.stalkSubalgebra x')) ∧
      (∀ x', (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) → IsIntegrallyClosed (M.stalkSubalgebra (f.base x')) →
        M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) := by
  obtain ⟨S₁, hS₁, M₁, f₁, hp₁, hc₁, hsp₁, hd₁, hpr₁, heq₁, hiso₁⟩ := hExistsBlowupModel K S M I hI
  obtain ⟨S₂, hS₂, M₂, f₂, hp₂, hc₂, hsp₂, hd₂, hic₂, heq₂, hiso₂⟩ := hNormalizationModel K S₁ M₁
  have hcomp : ∀ x', (f₂ ≫ f₁).base x' = f₁.base (f₂.base x') := fun x' => rfl
  refine ⟨S₂, hS₂, M₂, f₂ ≫ f₁, ?_, hCC K S S₁ S₂ M M₁ M₂ f₁ f₂ hc₁ hc₂, ?_, by rw [hsp₂, hsp₁], ?_, hic₂,
    ?_, ?_⟩
  · have := hp₁; have := hp₂; infer_instance
  · rw [morphismRestrict_comp]
    have i1 := hiso₁ V (fun x hx => (hV x hx).1)
    have i2 : IsIso (f₂ ∣_ f₁ ⁻¹ᵁ V) := hiso₂ _ (fun x hx => by
      have hx' : f₁.base x ∈ V := hx
      rw [heq₁ x (hV _ hx').1]; exact (hV _ hx').2)
    exact IsIso.comp_isIso' i2 i1
  · intro x'; rw [hcomp]; exact dominates_trans (hd₁ (f₂.base x')) (hd₂ x')
  · intro x'; exact isPrincipalAt_pullback_of_dominates M hDU hPL M₁ M₂ _ (hd₁ (f₂.base x')) (hd₂ x') (hpr₁ (f₂.base x'))
  · intro x' h1 hic
    rw [hcomp] at h1 hic ⊢
    have e1 : M₁.stalkSubalgebra (f₂.base x') = M.stalkSubalgebra (f₁.base (f₂.base x')) := heq₁ _ h1
    rw [heq₂ x' (by rw [e1]; exact hic), e1]

end NormalizedBlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
