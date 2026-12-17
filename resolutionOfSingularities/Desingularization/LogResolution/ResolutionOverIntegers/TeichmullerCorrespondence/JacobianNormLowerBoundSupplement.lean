import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBoundSupplement
section
open IsLocalRing
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (R : Subalgebra k K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X → R ∈ X → ∀ (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (s : ℕ) (x : Fin s → R) (μ₀ : Fin s → ℕ)
    (Del : R), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x →
    (∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → w.v ((∏ l, x l ^ μ₀ l : R) : K) ≤ w.v (Del : K)) →
    ∃ (μ : Fin s → ℕ) (u : R), IsUnit u ∧ Del = u * ∏ l, x l ^ μ l ∧ ∀ l, μ l ≤ μ₀ l

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBoundSupplement
