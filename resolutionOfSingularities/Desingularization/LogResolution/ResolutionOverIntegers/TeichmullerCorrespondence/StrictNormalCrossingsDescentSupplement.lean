import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescentSupplement
section
open IsLocalRing
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified : Prop :=
  ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing O'] [IsLocalRing O']
    [IsNoetherianRing O'] [IsRegularLocalRing O'] [Algebra O O'] [Module.Flat O O'] [IsLocalHom (algebraMap O O')]
    [Algebra.FormallyUnramified O O'] [Algebra.EssFiniteType O O']
    (s : ℕ) (x' : Fin s → O') (α' : Fin s → ℕ) (π₀ : O),
    Ideal.map (algebraMap O O') (maximalIdeal O) = maximalIdeal O' →
    Function.Bijective (ResidueField.map (algebraMap O O')) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x' → (∀ l, 1 ≤ α' l) →
    Ideal.span {algebraMap O O' π₀} = Ideal.span {∏ l, x' l ^ α' l} →
    (∀ l l', (Ideal.span {x' l}).comap (algebraMap O O') = (Ideal.span {x' l'}).comap (algebraMap O O') → l = l') →
    IsRegularLocalRing O ∧ ∃ x0 : Fin s → O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x0 ∧
      (∀ l, ∃ w : O', IsUnit w ∧ algebraMap O O' (x0 l) = x' l * w) ∧
      Ideal.span {π₀} = Ideal.span {∏ l, x0 l ^ α' l}

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescentSupplement
