import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.GenericFiberExtension
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.FunctionFieldBaseLevels

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ExistsDictionaryOfNormalComponents : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
      (∀ i, IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∃ (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (F₁ : ∀ i, FunctionFieldFormOverFracField g (K i)),
        (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) ∧
        (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → ∃ x : G i, (R : Set (K i)) = ((Mg i).stalkSubalgebra x : Set (K i))) ∧
        ∀ (L₀ : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₁ i ≤ F i) → (∀ i, (F i).toDiscreteSubfieldOver = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            IsValuationRingOfDiscreteSubfield g ι L₀ O' j → IsComponentDecompositionOfBaseChange g f O' j h K X F

theorem setup_of_fiber_conditions (h1 : GenericFiberIsDisjointUnionOfRegularModels.{u}) (h3 : IsGoodOfHorizontalGood.{u}) (h4 : ExistsDictionaryOfNormalComponents.{u}) : ExistsDictionaryOfSmoothGenericFiber.{u} := by
  intro kk _ _ _ O _ _ _ g _ ι hg hR X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, G, iG, Mg, γ, hF, hiso, hs, hreg⟩ := h1 kk O g ι hg X₀ f hsm
  have hgood := fun i => Desingularization.SemistableReduction.LevelSubrings.isIntegrallyClosed_and_good_of_isRegularLocalRing g.Eb (K i) (G i) (Mg i) (hreg i)
  obtain ⟨X, F₁, hV, hhor, hD⟩ := h4 kk O g ι hg hR X₀ f h K G Mg γ hF hiso hs (fun i => (hgood i).1)
  refine ⟨h, K, iF, iA, X, F₁, hF, hV, fun i R hRX hv => ?_, hD⟩
  obtain ⟨x, hx⟩ := hhor i R hRX hv
  exact h3 kk g (K i) R ((Mg i).stalkSubalgebra x) hx ((hgood i).2 x)

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
