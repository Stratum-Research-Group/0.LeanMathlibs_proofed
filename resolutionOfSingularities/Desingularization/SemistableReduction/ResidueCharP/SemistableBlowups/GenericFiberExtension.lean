import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.CompatibleModels
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.GenericFiberRegularEverywhere
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def GenericFiberIsDisjointUnionOfRegularModels : Prop :=
  ∀ (kk : Type u) [Field kk] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (g : RankOneBase kk) (ι : O →+* g.Eb), IsRankOneBaseFor O g ι →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (G : Fin h → Scheme.{u}) (_ : ∀ i, IsIntegral (G i)) (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
        (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
        (∀ i, IsFunctionField g (K i)) ∧ IsIso (Limits.Sigma.desc γ) ∧
        (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) ∧
        ∀ i, ∀ x : G i, IsRegularLocalRing ((G i).presheaf.stalk x)

def IsGoodOfHorizontalGood : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (R' : Subalgebra g.Eb K), (R : Set K) = (R' : Set K) →
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.SemistableReduction.LevelSubrings.unitIdealSheaf g.Eb K) R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R

end Desingularization.SemistableReduction.LevelIdeals
