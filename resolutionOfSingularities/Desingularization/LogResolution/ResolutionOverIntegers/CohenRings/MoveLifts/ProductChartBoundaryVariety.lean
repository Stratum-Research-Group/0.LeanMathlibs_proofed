import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.RegularLocalRingComap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingOfSnc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart

universe u

theorem logCoordinatesAscendToPolynomialChart (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : LogCoordinatesAscendToPolynomialChart κ := by
  intro Kb K _ _ _ _ N ι β hind hgen A h R' πR hA hh h0 hR' h1 C
  have hB := subalgebraSpec_properties κ
  have hS := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions.strictNormalCrossingsRegular κ
  have hc := comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR'
  have : IsLocalRing (R'.comap ι) := hB.loc_iff.1 (hB.spec_iff.1 hc).1
  have hregR : IsRegularLocalRing (R'.comap ι) :=
    ((hS Kb (fun _ => πR) (R'.comap ι) ⟨A, hA, hc⟩).1 ⟨C, mem_monoid_iff_nonneg_of_one_mem C h1⟩).1
  have hreg' : IsRegularLocalRing R' := isRegularLocalRing_of_isRegularLocalRing_comap ι β hind hgen hA hh h0 hR' hregR
  have hch := (isAffineChart_productChart_and_spec_eq ι β hind hgen A hA h hh h0).1
  have : IsLocalRing R' := hB.loc_iff.1 (hB.spec_iff.1 hR').1
  obtain ⟨m, z, hspan, hdim⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.LocalRingPoints.exists_span_eq_maximalIdeal_ringKrullDim_eq R'
  obtain ⟨C', -⟩ := (hS K (fun _ => spanIn R' (ι '' πR)) R' ⟨_, hch, hR'⟩).2 ⟨hreg', m, z, ∅, hspan, hdim, by
    rw [Finset.prod_empty, OneMemClass.coe_one,
      Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.LocalRingPoints.radicalIn_eq_of_one_mem (R := R') (I := spanIn R' (ι '' πR))
        (Submodule.subset_span (⟨1, h1, map_one ι⟩ : (1 : K) ∈ ι '' πR)),
      Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.LocalRingPoints.radicalIn_eq_of_one_mem (Set.mem_singleton 1)]⟩
  exact ⟨C'⟩

theorem productChartsFormBoundaryVariety (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : ProductChartsFormBoundaryVariety κ :=
  productChartsFormBoundaryVariety_of_logCoordinatesAscend κ (logCoordinatesAscendToPolynomialChart κ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
