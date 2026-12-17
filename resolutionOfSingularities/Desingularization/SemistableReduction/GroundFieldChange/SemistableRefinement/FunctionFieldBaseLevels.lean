import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.BaseChangeComponents
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.GoodModelRefinement

open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ForallFunctionFieldBaseLevels : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K], IsFunctionField g K → ∀ F : FunctionFieldFormOverFracField g K, IntegralClosureProperties F.valuation F.FormField

def ExistsDictionaryOfSmoothGenericFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (F₁ : ∀ i, FunctionFieldFormOverFracField g (K i)),
        (∀ i, IsFunctionField g (K i)) ∧ (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) ∧
        (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) ∧
        ∀ (L₀ : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₁ i ≤ F i) → (∀ i, (F i).toDiscreteSubfieldOver = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            IsValuationRingOfDiscreteSubfield g ι L₀ O' j → IsComponentDecompositionOfBaseChange g f O' j h K X F

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
