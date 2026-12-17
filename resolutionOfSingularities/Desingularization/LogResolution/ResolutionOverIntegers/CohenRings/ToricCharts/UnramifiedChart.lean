import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DifferentialsSpannedModulo
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace UnramifiedChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (weightZeroPart)

universe u

theorem existsUnramifiedChartAfterLocalizing (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ := by
  intro p _ κ _ _ red ee m sb t ph hFrobeniusLiftBase hpU hB K' K'' _ _ _ _ _ _ _ _ T E r c f hTS hNn H hp s1 hs1 hs1m hgen
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  have hs10 : s1 ≠ 0 := fun h => hs1m (h ▸ (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem)
  by_cases hs : H.s = 0
  · exact ⟨1, (weightZeroPart (K' := K') E).one_mem, one_not_mem_coordinateIdealSet H, fun _ => 0, differentialsSpannedMod_of_numBoundaryCoords_eq_zero H hTS hs (s1 * 1)⟩
  have hfm := mem_coordinateIdealSet_of_numBoundaryCoords_ne_zero H hs
  haveI hmax := saturatedCoordinateIdeal_isMaximal H hB hT hs1 hs10 hs1m
  have hg : (⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1)) ∈ saturatedCoordinateIdeal H hB hT hs1 hs10 :=
    ⟨0, by rw [pow_zero, one_mul]; exact hfm⟩
  obtain ⟨y, rA, hr1, hspan⟩ := exists_smul_mem_span_kaehlerD_quotient_of_isPBasis p red hFrobeniusLiftBase.red_surj sb hFrobeniusLiftBase.pbasis (finiteType_weightZeroPart_away hB hTS hs1 hs10)
    ⟨_, mem_weightZeroPart_away hTS s1⟩ (algebraMap_mem_span_of_map_eq_zero hFrobeniusLiftBase hTS hNn s1) (saturatedCoordinateIdeal H hB hT hs1 hs10) hg
    {a : weightZeroPart (K' := K') (away E s1) | (a : K'') ∈ weightZeroMonomialsInIdeal H} (span_weightZeroMonomialsInIdeal_eq_saturatedCoordinateIdeal H hB hTS hs1 hs10 hgen)
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_weightZeroPart hB hT hs1 hs10 rA.2
  have hrm : rA ∉ saturatedCoordinateIdeal H hB hT hs1 hs10 := fun h =>
    hmax.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using (saturatedCoordinateIdeal H hB hT hs1 hs10).sub_mem h hr1))
  have httm : s1 ^ k * (rA : K'') ∉ coordinateIdealSet H := fun h => hrm ⟨k, h⟩
  have htt0 : s1 ^ k * (rA : K'') ≠ 0 :=
    fun h => httm (h ▸ (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem)
  exact ⟨s1 ^ k * rA, hk, httm, fun i => (y i : K''), differentialsSpannedMod_away_mul H hB hTS hs1 hs10 hk htt0 y rA k rfl hspan⟩

end UnramifiedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
