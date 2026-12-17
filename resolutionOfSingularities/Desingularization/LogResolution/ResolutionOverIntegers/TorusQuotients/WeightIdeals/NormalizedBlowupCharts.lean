import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

def GradedChartDecomposition : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K''] [Algebra k K'']
  [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (T : K'') (E : Subalgebra k K'') (r : ℕ) (c : K'),
  Transcendental K' T → 0 < r → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E → IsWeightInvariant (K' := K') T E → IsUnitIn E (algebraMap K' K'' c * T ^ r) →
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (comapBase (K := K') E) ∧
  (∀ l : ℤ, ∃ S : Set K'', S.Finite ∧ S ⊆ E ∧ (∀ g ∈ S, HasWeight (K' := K') T l g) ∧
    {g | g ∈ E ∧ HasWeight (K' := K') T l g} ⊆ spanIn (weightZeroPart (K' := K') E) S) ∧
  (∀ R ∈ spec E, comapBase (K := K') R ∈ spec (comapBase (K := K') E)) ∧
  (∀ R ∈ spec E, ∀ l : ℤ, weightIdeal (K' := K') T l R = spanIn R {g | g ∈ E ∧ HasWeight (K' := K') T l g})

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
