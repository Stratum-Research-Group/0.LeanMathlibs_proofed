import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
section

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsZariskiChartAtSncPoint (k : Type u) [CommRing k] : Prop :=
  ∀ M : Submonoid ℤ, IsLocalization M k →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) (W U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (R : Subalgebra k K),
    F.IsBlowupModel W → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U W → R ∈ U → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R → (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R →
    ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U, R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrdegAddOneEqChartRank (k : Type u) [CommRing k] : Prop :=
  ∀ M : Submonoid ℤ, IsLocalization M k →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K)
    (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U), (∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, (1 : K) ∉ π R) → Algebra.trdeg k K + 1 = c.n

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
