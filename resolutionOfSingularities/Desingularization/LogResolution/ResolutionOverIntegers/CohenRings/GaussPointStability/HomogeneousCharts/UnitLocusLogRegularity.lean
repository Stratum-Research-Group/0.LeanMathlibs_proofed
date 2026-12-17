import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.RegularBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity

open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem isLogRegularAtUnitLocus_of_chartAxioms (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.IsLogRegularAtUnitLocus k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hT R hR R'' hR'' hfU
  have : IsNoetherianRing k := hW.noeth
  have hSR : IsRegularLocalRingOfSnc k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc k
  have hER : E ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  have hdom : Dominates R'' R := by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR''
    rwa [show R₀ = R from hR₀] at hd
  have hfR : algebraMap K' K'' f ∈ R := hER hT.f_mem
  have hfU' : IsUnitIn R (algebraMap K' K'' f) := WeightIdealProduct.isUnitIn_of_dominates hdom hfR hfU
  have hTUnit : IsUnitIn R T := by
    obtain ⟨N, hN⟩ := hT.T_div R hR
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hN
    have ha' : (a : K'') * T = (algebraMap K' K'' f) ^ N := ha
    have hfN : (algebraMap K' K'' f) ^ N ≠ 0 := pow_ne_zero _ hfU'.2.1
    have hT0 : T ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ha'
      exact hfN ha'.symm
    refine ⟨hER hT.T_mem, hT0, ?_⟩
    have e : T⁻¹ = (a : K'') * ((algebraMap K' K'' f)⁻¹) ^ N := by
      have ha0 : (a : K'') ≠ 0 := left_ne_zero_of_mul (by rw [ha']; exact hfN)
      rw [inv_pow, ← ha', mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [e]
    exact R.mul_mem a.2 (pow_mem hfU'.2.2 N)
  have heq : R'' = R := LogRegularityOfRegularLocalRing.eq_of_mem_normalizedBlowup_of_isUnitIn hB hT.chart hR hR'' hTUnit
  rw [heq]
  constructor
  · obtain ⟨C, -⟩ := hT.snc R hR
    exact ⟨C⟩
  · obtain ⟨hch0, -, hsp, -⟩ :=
      gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit
    have hpt := hB.pt (⟨comapBase (K := K') E, hch0, hsp R hR⟩ : IsChartPoint (comapBase (K := K') R))
    have : IsLocalRing (comapBase (K := K') R) := hB.loc_iff.1 hpt.1
    have : IsNoetherianRing (comapBase (K := K') R) := hpt.2.2.2.1
    have hreg : IsRegularLocalRing R := hSR K'' _ R ⟨E, hT.chart, hR⟩ (hT.snc R hR)
    have := LogRegularityOfRegularLocalRing.isRegularLocalRing_comapBase hR hT.inv hTUnit hT.tr hreg
    apply LogRegularityOfRegularLocalRing.isLogRegular_of_isRegularLocalRing
    have hfd : IsUnitIn (comapBase (K := K') R) f := LogRegularityOfRegularLocalRing.isUnitIn_algebraMap_iff.1 hfU'
    refine Submodule.mem_span_singleton.2 ⟨⟨f⁻¹, hfd.2.2⟩, ?_⟩
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ hfd.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
