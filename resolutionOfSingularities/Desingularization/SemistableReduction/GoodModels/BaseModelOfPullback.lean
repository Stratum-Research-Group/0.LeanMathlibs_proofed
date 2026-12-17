import Desingularization.SemistableReduction.GoodModels.ModelOfScheme
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkSubalgebraLocalization

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

def ExistsPullbackModel : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K), L ≤ L' →
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (κ' : O' ≃+* L'.valuation.integer),
    (∀ a : O, ((κ' (algebraMap O O' a) : L'.E) : g.Eb) = ((κ a : L.E) : g.Eb)) → Module.Finite O O' →
  ∀ (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (MF : Desingularization.SemistableReduction.BlowupModels.SeparatedModel X₀ L.valuation L.FormField),
    (∀ y : O, MF.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E)) → Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
    ∃ (_ : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))))
      (M' : Desingularization.SemistableReduction.BlowupModels.SeparatedModel (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) L'.valuation L'.FormField),
      (∀ y : O', M'.baseFunction (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y =
        algebraMap L'.E L'.FormField (κ' y : L'.E)) ∧
      ∀ (U : X₀.Opens), IsAffineOpen U → ∀ hη : genericPoint X₀ ∈ U,
        ∃ hη' : genericPoint _ ∈ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⁻¹ᵁ U,
          Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage M' _ hη' = L'.restrictSubalgebra (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη))

def PullbackModelSpaceEqFormModel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L X) (s' : FormModel L' X), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → L ≤ L' →
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    (X₀ : Scheme.{u}) [IsIntegral X₀] (f : X₀ ⟶ Spec (CommRingCat.of O)) (MF : Desingularization.SemistableReduction.BlowupModels.SeparatedModel X₀ L.valuation L.FormField),
    MF.stalkSpace = s.𝒳 → (∀ y : O, MF.baseFunction f y = algebraMap L.E L.FormField (κ y : L.E)) → LocallyOfFiniteType f →
  ∀ (Z : Scheme.{u}) [IsIntegral Z] (p : Z ⟶ X₀) [IsAffineHom p] (M' : Desingularization.SemistableReduction.BlowupModels.SeparatedModel Z L'.valuation L'.FormField),
    (∀ (U : X₀.Opens), IsAffineOpen U → ∀ hη : genericPoint X₀ ∈ U,
      ∃ hη' : genericPoint Z ∈ p ⁻¹ᵁ U, Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage M' _ hη' = L'.restrictSubalgebra (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη))) →
    M'.stalkSpace = s'.𝒳

set_option backward.isDefEq.respectTransparency.types false in
theorem baseModel_of_pullbackModel (hP : ExistsPullbackModel.{u}) (hS : PullbackModelSpaceEqFormModel.{u}) : ExistsBaseChangeModel.{u} := by
  intro kk _ _ _ g _ K _ _ L X s hF hV O _ _ _ κ X₀ _ f M hsp hfn hin L' s' O' _ _ _ _ κ' hLL hκ hfin
  obtain ⟨hsep, hlft, hqc, hfl, -⟩ := id hin
  obtain ⟨MF, rfl⟩ := modelOfScheme L.E L.valuation O κ L.FormField X₀ f M hsep hfn
  obtain ⟨hZ, M', hfn', hA⟩ := hP kk g K L L' hLL O κ O' κ' hκ hfin X₀ f MF hfn hin
  refine ⟨hZ, M'.toValuedFunctionFieldModel, ?_, hfn', inferInstance, inferInstance, inferInstance, inferInstance⟩
  have h1 : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap O O'))) := inferInstance
  have h2 : IsAffineHom (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) :=
    MorphismProperty.pullback_fst _ _ h1
  exact hS kk g K L L' X s s' hV hLL O κ X₀ f MF hsp hfn hlft _ _ M' hA

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
