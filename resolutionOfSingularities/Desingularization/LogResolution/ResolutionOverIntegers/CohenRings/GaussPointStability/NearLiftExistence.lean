import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra (eq_of_isSeparatedSpace_of_dominates)
universe u

theorem existsLiftNearOfMemBallOfSeparated_of_chartDistanceIndependent (k : Type u) [CommRing k] (hChartDistanceIndependent : ChartDistanceIndependent k) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k := by
  intro K K' _ _ _ _ p _ O _ _ _ V m t hAC hCy π U hU ι c P Q j τ r strict hj hr hstr hball
  obtain ⟨c₀, j₀, j₀', τ₀, τ₀', hP₀, hQ₀, hsc₀, hd₀⟩ := hball
  have hq := isPrime_centerIdeal hCy P ι c.A hj.1
  have hq₀ := isPrime_centerIdeal hCy P ι c₀.A hP₀.1
  have hR : localizationAt c.A (centerIdeal hCy P ι c.A hj.1) ∈ spec c.A := ⟨_, hq, rfl⟩
  have hR₀ : localizationAt c₀.A (centerIdeal hCy P ι c₀.A hP₀.1) ∈ spec c₀.A := ⟨_, hq₀, rfl⟩
  have hdom := dominates_localization hCy P ι c.A hj.1
  have hdom₀ := dominates_localization hCy P ι c₀.A hP₀.1
  have heq : localizationAt c.A (centerIdeal hCy P ι c.A hj.1) = localizationAt c₀.A (centerIdeal hCy P ι c₀.A hP₀.1) :=
    eq_of_isSeparatedSpace_of_dominates hU (unitBallSubalgebra hCy P ι) (c.sub hR) (c₀.sub hR₀) hdom hdom₀
  have hQR : localizationAt c₀.A (centerIdeal hCy P ι c₀.A hP₀.1) ≤ unitBallSubalgebra hCy Q ι := by
    refine localization_le_of_seminorm_eq_one hCy Q ι c₀.A _ hq₀ hQ₀.1 fun b hb => ?_
    exact seminorm_eq_one_of_isNear hCy c₀ ι P Q hP₀ hQ₀ hsc₀ b (le_antisymm (hP₀.1 _ b.2).2 (not_lt.1 hb))
  have hRQ : localizationAt c.A (centerIdeal hCy P ι c.A hj.1) ≤ unitBallSubalgebra hCy Q ι := heq ▸ hQR
  have hQc : ∀ a ∈ c.A, ι a ∈ Q.R ∧ Q.seminorm (ι a) ≤ 1 := fun a ha => hRQ (AdjoinInverseChart.le_localizationAt _ _ ha)
  have hR' : localizationAt c.A (centerIdeal hCy P ι c.A hj.1) ∈ spec c₀.A := heq ▸ hR₀
  set R := localizationAt c.A (centerIdeal hCy P ι c.A hj.1) with hRdef
  set xa : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hxa
  set xa₀ : K := ((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A) : K) with hxa₀
  have hπ := c.pi R hR
  have hπ₀ := c₀.pi R hR'
  have m₀ : xa₀ ∈ π R := by rw [hπ₀]; exact Submodule.subset_span rfl
  have m : xa ∈ π R := by rw [hπ]; exact Submodule.subset_span rfl
  rw [hπ] at m₀
  rw [hπ₀] at m
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.1 m₀
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.1 m
  rw [Subalgebra.smul_def, smul_eq_mul] at hr₁ hr₂
  have hxaR : xa ∈ R := AdjoinInverseChart.le_localizationAt _ _ (∏ i, c.xA i ^ c.C.α i : c.A).2
  have hxa₀R : xa₀ ∈ R := by rw [heq]; exact AdjoinInverseChart.le_localizationAt _ _ (∏ i, c₀.xA i ^ c₀.C.α i : c₀.A).2
  have le1 : Q.seminorm (ι xa₀) ≤ Q.seminorm (ι xa) := by
    rw [← hr₁, map_mul, seminorm_mul hCy Q (hRQ r₁.2).1 (hRQ hxaR).1]
    exact mul_le_of_le_one_left (seminorm_nonneg Q _) (hRQ r₁.2).2
  have le2 : Q.seminorm (ι xa) ≤ Q.seminorm (ι xa₀) := by
    rw [← hr₂, map_mul, seminorm_mul hCy Q (hRQ r₂.2).1 (hRQ hxa₀R).1]
    exact mul_le_of_le_one_left (seminorm_nonneg Q _) (hRQ r₂.2).2
  have hQxa : Q.seminorm (ι xa) = (V.v (∏ i, τ₀' i ^ c₀.C.α i) : ℝ) :=
    (le_antisymm le2 le1).trans (seminorm_monomial_eq_of_isChartLift hCy c₀ ι Q hQ₀)
  have hpos : 0 < Q.seminorm (ι xa) := by
    rw [hQxa]
    have h0 : V.v (∏ i, τ₀' i ^ c₀.C.α i) ≠ 0 := fun h => hQ₀.2.1.2.1 (V.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.2 h0
  have hlt : Q.seminorm (ι xa) < 1 := by rw [hQxa]; exact_mod_cast hQ₀.2.1.2.2
  obtain ⟨j', τ', hQ'⟩ := exists_isChartLift_of_monomial_seminorm_pos_lt_one hCy hX hAC c ι Q hQc hpos hlt
  have h1 : (1 : K) ∉ π R := by
    rw [hπ]
    intro h1
    obtain ⟨r₃, hr₃⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at hr₃
    have hPxa := seminorm_monomial_eq_of_isChartLift hCy c ι P hj
    have e : P.seminorm (ι ((r₃ : K) * xa)) = P.seminorm (ι 1) := by rw [hr₃]
    rw [map_mul, seminorm_mul hCy P (hdom.1 r₃.2).1 (hdom.1 hxaR).1, map_one, seminorm_one hCy] at e
    have : P.seminorm (ι xa) < 1 := by rw [hPxa]; exact_mod_cast hj.2.1.2.2
    have h2 := mul_le_of_le_one_left (seminorm_nonneg P (ι xa)) (hdom.1 r₃.2).2
    linarith
  have hC := centeredAt_localization_of_isChartLift hCy c ι P hj
  have hC₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsCentredAt V c₀ j₀ R := by rw [heq]; exact centeredAt_localization_of_isChartLift hCy c₀ ι P hP₀
  have hdlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀' < 1 := by
    cases strict
    · rw [if_neg Bool.false_ne_true] at hd₀; exact lt_of_le_of_lt hd₀ (hstr rfl)
    · rw [if_pos rfl] at hd₀; exact lt_of_lt_of_le hd₀ hr
  obtain ⟨hsc, hdeq⟩ := hChartDistanceIndependent K p π U U c c₀ R hR hR' h1 O V hAC j j' j₀ j₀' τ τ' τ₀ τ₀' hj.2.1 hQ'.2.1
    hP₀.2.1 hQ₀.2.1 hC hC₀ (samePoint_of_isChartLift hCy c c₀ ι P hj hP₀) (samePoint_of_isChartLift hCy c c₀ ι Q hQ' hQ₀) hsc₀ hdlt
  exact ⟨j', τ', hQ', hsc, by rw [hdeq]; exact hd₀⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
