import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.LocalToGlobalSemistability.ComponentwiseGluing
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsValuationRingOfDiscreteSubfield {kk : Type u} [Field kk] {O : Type u} [CommRing O] (g : RankOneBase kk) (ι : O →+* g.Eb) {B : Subfield g.Eb} (L₀ : DiscreteSubfieldOver g B)
    (O' : Type u) [CommRing O'] [Algebra O O'] (j : O' →+* g.Eb) : Prop :=
  Function.Injective j ∧ (∀ a : O, j (algebraMap O O' a) = ι a) ∧
    ∀ x : g.Eb, (∃ y : O', j y = x) ↔ (x ∈ L₀.E ∧ g.vE x ≤ 1)

def DiscreteSubfieldRingIsLocalizationOfIntegralClosure : Prop :=
  ∀ (kk : Type u) [Field kk] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (g : RankOneBase kk) (ι : O →+* g.Eb), IsRankOneBaseFor O g ι → ∀ L₀ : DiscreteSubfieldOverFracField g,
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra O E') (_ : Algebra (FractionRing O) E')
      (_ : IsScalarTower O (FractionRing O) E') (_ : FiniteDimensional (FractionRing O) E')
      (M : Ideal (integralClosure O E')) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M)) (j : Localization.AtPrime M →+* g.Eb),
      IsValuationRingOfDiscreteSubfield g ι L₀ (Localization.AtPrime M) j

end Desingularization.SemistableReduction.LevelIdeals
