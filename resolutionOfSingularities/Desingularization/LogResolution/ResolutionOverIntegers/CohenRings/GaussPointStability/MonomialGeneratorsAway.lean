import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryTubeMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.memAwayOfValuationLeOne_of_valuativeCriterion [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hVT : ValuativeCriterion k) : StableNormOnToricChart.MemAwayOfValuationLeOne k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red eB mt sB tB φB hBlowupModel F₀ l X' _ c E f _ hT hfT hf0 hAX g K₀ hgA hval
  have hA := (hB.away_chart hT hfT hf0).1
  have hTA : toricChart c.A (E : Set K') ≤ away (toricChart c.A (E : Set K')) f := fun x hx =>
    (hB.mem_away hfT hf0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  have hcA : mapToExtensionField (K' := K') c.A ≤ away (toricChart c.A (E : Set K')) f := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hTA (algebraMap_mem_toricChart ha)
  exact mem_of_forall_boundaryTube_toFun_le_one hB hPt hVT c hA hcA hAX hgA hval

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.admissibleIdealMonomialGeneratorsAway_of_modelProperties [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hI : IdealSheafProperties k) : StableNormOnToricChart.AdmissibleIdealMonomialGeneratorsAway k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red eB mt sB tB φB hBlowupModel F₀ l X' _ c E f hE hT hfT hfhom hf0 hA hInv hAX J hJ
  classical
  have hTA : toricChart c.A (E : Set K') ≤ away (toricChart c.A (E : Set K')) f := fun x hx =>
    (hB.mem_away hfT hf0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  have hcA : mapToExtensionField (K' := K') c.A ≤ away (toricChart c.A (E : Set K')) f := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hTA (algebraMap_mem_toricChart ha)
  obtain ⟨S, hSfin, ⟨hSA, hgen⟩, hShom, -, hSne⟩ := hI.inv_fin hJ.1 hJ.2.1 hA hInv hAX
  obtain ⟨r, e, he⟩ := exists_fin_range_eq_of_finite hSfin
  have heS : ∀ i, e i ∈ S := fun i => he ▸ ⟨i, rfl⟩
  choose n hn using fun i => (hB.mem_away hfT hf0).1 (hSA (heS i))
  obtain ⟨df, hdf⟩ := hfhom
  have hrep : ∀ i, ∃ (s : c.A) (χ : K'), IsLaurentMonomial c X'.v χ ∧ f ^ n i * e i = chartElement (K' := K') c s * χ :=
    fun i => by
      obtain ⟨d, hd⟩ := hShom (e i) (heS i)
      exact exists_eq_chartElement_mul_of_mem_toricChart_of_mem_piece hB c (fun χ hχ => hE χ hχ) (hn i) (pow_mul_mem_piece X'.F.G hdf hd (n i))
  choose s χ hχ hes using hrep
  obtain ⟨K₀, hK₀⟩ := exists_forall_mul_chartBoundaryGenerator_pow_mem hB hPt hM c hA hcA hAX hχ
  have hfu : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), ∀ i, IsUnitIn R' (f ^ n i) := by
    intro R' hR' i
    have hAR : away (toricChart c.A (E : Set K')) f ≤ R' := (hB.spec_iff.1 hR').2.1
    have hfi : f⁻¹ ∈ R' := hAR (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
    exact ⟨pow_mem (hAR (hTA hfT)) _, pow_ne_zero _ hf0, by rw [← inv_pow]; exact pow_mem hfi _⟩
  have hspan : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f),
      J R' = spanIn R' (Set.range fun i => chartElement (K' := K') c (s i) * χ i) := by
    intro R' hR'
    have e1 : (Set.range fun i => chartElement (K' := K') c (s i) * χ i) = Set.range fun i => f ^ n i * e i := by
      congr 1; funext i; exact (hes i).symm
    rw [hgen R' hR', e1, spanIn_range_isUnitIn_mul (fun i => f ^ n i) e (hfu R' hR'), he]
  have hSA' : (Set.range fun i => chartElement (K' := K') c (s i) * χ i) ⊆ away (toricChart c.A (E : Set K')) f := by
    rintro _ ⟨i, rfl⟩; show chartElement (K' := K') c (s i) * χ i ∈ _; rw [← hes i]; exact hTA (hn i)
  obtain ⟨M, hMS⟩ := exists_chartBoundaryGenerator_pow_mem_spanIn hB hPt hM c hcA hAX hJ.2.2 hSA' hspan
  refine ⟨r, s, χ, K₀, M, ?_, hχ, hK₀, fun i => hSA' ⟨i, rfl⟩, hspan, fun R' hR' => ?_⟩
  · obtain ⟨z, hz⟩ := hSne
    rw [← he] at hz
    obtain ⟨i, -⟩ := hz
    exact Fin.pos i
  · rw [hspan R' hR']; exact hB.span_local.1 hMS R' hR'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
