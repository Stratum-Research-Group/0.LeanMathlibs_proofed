import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedAndNormalProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.SemistableReduction.SeriesFamilies.TorificationLattice
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase (k : Type u) [CommRing k] (p : ℕ) : Prop :=
  (IsDomain k ∧ IsNoetherianRing k ∧ CharZero k) ∧ p.Prime ∧ ¬ IsUnit (p : k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PerfectResidueFields k p

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)
    (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : Subalgebra k K'' :=
  Algebra.adjoin k ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E : Set K'') ∪ H.χ '' _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightGenerators {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)
    (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : Prop :=
  ∀ l, g l ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc ∧ H.wt (g l) = (l : ℕ)
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ExistsHomogeneousChartData : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K''] [Algebra k K'']
  [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ)
  (c f : K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f →
  ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec E, algebraMap K' K'' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R →
    ∃ s : K', algebraMap K' K'' s ∈ E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K' K'' s) ∧
      Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (algebraMap K' K'' s)) r f)

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
