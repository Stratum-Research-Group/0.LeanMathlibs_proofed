import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SeparatedBlowupModels
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.FactorizationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
  [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem exists_mul_eq_of_mem_of_center {Q : UntiltPoint Vp k K t} {A R : Subalgebra k K} (hR : R ∈ spec A) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) :
    ∀ x ∈ R, ∃ a d : A, Q.seminorm (d : K) = 1 ∧ x * (d : K) = (a : K) := by
  obtain ⟨q, hq, rfl⟩ := hR
  intro x hx
  obtain ⟨a, d, hd, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A q hq hx
  have hU : IsUnitIn (localizationAt A q) (d : K) := ⟨Algebra.subset_adjoin (Or.inl d.2),
    fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact q.zero_mem), Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩)⟩
  have h1 := hc.2 _ hU.1
  exact ⟨a, d, le_antisymm h1.1 (not_lt.1 fun h => h1.2.1 h hU), e⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.FactorizationAtCenter
