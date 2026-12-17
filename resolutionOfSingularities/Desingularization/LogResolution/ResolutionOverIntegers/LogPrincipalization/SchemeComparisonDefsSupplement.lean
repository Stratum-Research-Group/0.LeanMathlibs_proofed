import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section
variable (k : Type u) [CommRing k]

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NotIsUnitAndNeZeroInLocalization : Prop := ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∧ (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≠ 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ModelOfFlatSeparatedFiniteType : Prop := ∀ (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))),
  LocallyOfFiniteType f → QuasiCompact f → IsSeparated f → Flat f →
  ∃ (K : Type u) (_ : Field K) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K)
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel X (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K), M.s = f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsEquivariantBoundaryVariety : Prop := ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal X π → (∀ R ∈ X, (p : K) ∈ π R) →
  (∀ R ∈ X, (1 : K) ∈ π R → IsRegularLocalRing R) → ∃ F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K 0, F.X = X ∧ F.π = π
end
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefsSupplement
