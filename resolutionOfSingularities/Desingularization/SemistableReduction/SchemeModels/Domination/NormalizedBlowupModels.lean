import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_normalizedBlowup_model (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (I : S.IdealSheafData) (hI : I ≠ ⊥)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x) ∧ IsIntegrallyClosed (M.stalkSubalgebra x)) :
    ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
      IsProper f ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f ∧ IsIso (f ∣_ V) ∧ M'.spaceOfStalks = Desingularization.SemistableReduction.SchemeModels.normalization (Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I)) ∧
      (∀ x', _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧ (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) ∧
      (∀ x', Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I)) (M'.stalkSubalgebra x')) ∧
      (∀ x', (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) → IsIntegrallyClosed (M.stalkSubalgebra (f.base x')) →
        M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) := by
  obtain ⟨S₁, hS₁, M₁, f₁, hpf₁, hc₁, hsp₁, hd₁, hpr₁, heq₁, hiso₁⟩ := hBM K S M I hI
  obtain ⟨S₂, hS₂, M₂, g, hpg, hc₂, hsp₂, hd₂, hic₂, heq₂, hiso₂⟩ := hNM K S₁ M₁
  have hdom : ∀ x', _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra x')
      (M.stalkSubalgebra (f₁.base (g.base x'))) := fun x' =>
    ⟨(hd₁ (g.base x')).1.trans (hd₂ x').1, (hd₁ (g.base x')).2.trans (hd₂ x').2⟩
  refine ⟨S₂, hS₂, M₂, g ≫ f₁, inferInstance, hCC K S S₁ S₂ M M₁ M₂ f₁ g hc₁ hc₂, ?_, ?_, hdom, hic₂, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    have i1 := hiso₁ V (fun x hx => (hV x hx).1)
    have i2 := hiso₂ (f₁ ⁻¹ᵁ V) (fun x hx => by
      rw [heq₁ x (hV _ hx).1]
      exact (hV _ hx).2)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ i2 i1
  · rw [hsp₂, hsp₁]
  · intro x'
    exact isPrincipalAt_of_dominates M hDU hPL M₁ M₂ _ (hd₁ (g.base x')) (hd₂ x') (hpr₁ (g.base x'))
  · intro x' h1 hic
    have e1 := heq₁ (g.base x') h1
    rw [heq₂ x' (by rw [e1]; exact hic), e1]
    rfl

theorem exists_normalizedBlowup_model_of_isCoherentIdeal (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hic : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x))
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J) (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ J (M.stalkSubalgebra x)) :
    ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
      IsProper f ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f ∧ IsIso (f ∣_ V) ∧ M'.spaceOfStalks = _root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks J ∧
      (∀ x', _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧ (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) := by
  obtain ⟨I, hI, hIJ⟩ := hSI K S M J hvar hJ
  have hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y :=
    fun x y h => stalkSubalgebra_injective M hPL hDU h
  have hbl : Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I) =
      Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks J := by
    ext R'
    simp only [Desingularization.SemistableReduction.SchemeModels.blowup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨R, hR, rest⟩
      obtain ⟨x, rfl⟩ : R ∈ Set.range M.stalkSubalgebra := hR
      exact ⟨_, Set.mem_range_self x, by rwa [← hIJ x]⟩
    · rintro ⟨R, hR, rest⟩
      obtain ⟨x, rfl⟩ : R ∈ Set.range M.stalkSubalgebra := hR
      exact ⟨_, Set.mem_range_self x, by rwa [hIJ x]⟩
  have hnb : _root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks J =
      Desingularization.SemistableReduction.SchemeModels.normalization
        (Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks J) := by
    refine hNE K M.spaceOfStalks J ?_ ?_
    · intro R hR
      obtain ⟨x, rfl⟩ : R ∈ Set.range M.stalkSubalgebra := hR
      exact hPL K S M x
    · intro R hR
      obtain ⟨x, rfl⟩ : R ∈ Set.range M.stalkSubalgebra := hR
      refine ⟨germGenerators M I x, germGenerators_subset M I x, ?_⟩
      rw [← hIJ x]
      exact idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators M hinj I x
  obtain ⟨S', hS', M', f, hp, hc, hiso, hsp, hd, hic', -, -⟩ :=
    exists_normalizedBlowup_model hBM hNM hCC hPL hDU M I hI V
      (fun x hx => ⟨by rw [hIJ x]; exact hV x hx, hic x⟩)
  refine ⟨S', hS', M', f, hp, hc, hiso, ?_, hd, hic'⟩
  rw [hsp, hbl, hnb]

end Domination
end Desingularization.SemistableReduction.SchemeModels
