import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartLiftCenter
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.SeminormOfSameCenter
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpaceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.LiftOfBallMember
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.existsLiftOfMemBall_of_chartDistanceIndependent (k : Type u) [CommRing k] (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependent k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.ExistsLiftOfMemBall k := by
  intro K K' _ _ _ _ p _ O _ _ _ V _ hAC hCy π U hU ι c P Q j τ r strict hj hr hstr hball
  obtain ⟨c₀, j₀, j₀', τ₀, τ₀', hP₀, hQ₀, hsc₀, hd₀⟩ := hball
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal_isPrime hCy P ι c.A hj.1
  have hq₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal_isPrime hCy P ι c₀.A hP₀.1
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c.A hj.1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := ⟨_, hq, rfl⟩
  have hR₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c₀.A hP₀.1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A := ⟨_, hq₀, rfl⟩
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.dominates_localizationAt_centerIdeal hCy P ι c.A hj.1
  have hdom₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.dominates_localizationAt_centerIdeal hCy P ι c₀.A hP₀.1
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c.A hj.1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c₀.A hP₀.1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.eq_of_isSeparatedSpace_of_dominates hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy P ι) (c.sub hR) (c₀.sub hR₀) hdom hdom₀
  have hQR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c₀.A hP₀.1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy Q ι := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.localizationAt_le_unitBallSubalgebra hCy Q ι c₀.A _ hq₀ hQ₀.1 fun b hb => ?_
    obtain ⟨s, rfl⟩ := c₀.surj b
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_one_of_hasSameCenter hCy c₀ ι P Q hP₀ hQ₀ hsc₀ s (le_antisymm (hP₀.1 _ (c₀.σ s).2).2 (not_lt.1 hb))
  have hRQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c.A hj.1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy Q ι := heq ▸ hQR
  have hQc : ∀ a ∈ c.A, ι a ∈ Q.R ∧ Q.seminorm (ι a) ≤ 1 := fun a ha => hRQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ ha)
  have hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c.A hj.1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A := heq ▸ hR₀
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy P ι c.A hj.1) with hRdef
  set xa : K := ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) with hxa
  set xa₀ : K := ((c₀.σ (∏ i, c₀.C.coord i ^ c₀.C.α i) : c₀.A) : K) with hxa₀
  have hπ := c.pi R hR
  have hπ₀ := c₀.pi R hR'
  have m₀ : xa₀ ∈ π R := by rw [hπ₀]; exact Submodule.subset_span rfl
  have m : xa ∈ π R := by rw [hπ]; exact Submodule.subset_span rfl
  rw [hπ] at m₀
  rw [hπ₀] at m
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.1 m₀
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.1 m
  rw [Subalgebra.smul_def, smul_eq_mul] at hr₁ hr₂
  have hxaR : xa ∈ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ (c.σ _).2
  have hxa₀R : xa₀ ∈ R := by rw [heq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ (c₀.σ _).2
  have le1 : Q.seminorm (ι xa₀) ≤ Q.seminorm (ι xa) := by
    rw [← hr₁, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy Q (hRQ r₁.2).1 (hRQ hxaR).1]
    exact mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg Q _) (hRQ r₁.2).2
  have le2 : Q.seminorm (ι xa) ≤ Q.seminorm (ι xa₀) := by
    rw [← hr₂, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy Q (hRQ r₂.2).1 (hRQ hxa₀R).1]
    exact mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg Q _) (hRQ r₂.2).2
  have hQxa : Q.seminorm (ι xa) = (V.v (∏ i, τ₀' i ^ c₀.C.α i) : ℝ) :=
    (le_antisymm le2 le1).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_monomial_eq_of_isChartLift hCy c₀ ι Q hQ₀)
  have hpos : 0 < Q.seminorm (ι xa) := by
    rw [hQxa]
    have h0 : V.v (∏ i, τ₀' i ^ c₀.C.α i) ≠ 0 := fun h => hQ₀.2.1.2.1 (V.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.2 h0
  have hlt : Q.seminorm (ι xa) < 1 := by rw [hQxa]; exact_mod_cast hQ₀.2.1.2.2
  obtain ⟨j', τ', hQ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.exists_isChartLift_of_monomial_seminorm_pos_lt_one hCy hAC c ι Q hQc hpos hlt
  have h1 : (1 : K) ∉ π R := by
    rw [hπ]
    intro h1
    obtain ⟨r₃, hr₃⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at hr₃
    have hPxa := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_monomial_eq_of_isChartLift hCy c ι P hj
    have e : P.seminorm (ι ((r₃ : K) * xa)) = P.seminorm (ι 1) := by rw [hr₃]
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy P (hdom.1 r₃.2).1 (hdom.1 hxaR).1, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_one hCy] at e
    have : P.seminorm (ι xa) < 1 := by rw [hPxa]; exact_mod_cast hj.2.1.2.2
    have h2 := mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg P (ι xa)) (hdom.1 r₃.2).2
    linarith
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centeredAt_localization_of_isChartLift hCy c ι P hj
  have hC₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt V c₀ j₀ R := by rw [heq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centeredAt_localization_of_isChartLift hCy c₀ ι P hP₀
  have hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' < 1 := by
    cases strict
    · rw [if_neg Bool.false_ne_true] at hd₀; exact lt_of_le_of_lt hd₀ (hstr rfl)
    · rw [if_pos rfl] at hd₀; exact lt_of_lt_of_le hd₀ hr
  obtain ⟨hsc, hdeq⟩ := hCI K p π U U c c₀ R hR hR' h1 O V hAC j j' j₀ j₀' τ τ' τ₀ τ₀' hj.2.1 hQ'.2.1
    hP₀.2.1 hQ₀.2.1 hC hC₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.samePoint_of_isChartLift hCy c c₀ ι P hj hP₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.samePoint_of_isChartLift hCy c c₀ ι Q hQ' hQ₀) hsc₀ hdlt
  exact ⟨j', τ', hQ', hsc, by rw [hdeq]; exact hd₀⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.LiftOfBallMember
