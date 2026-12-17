import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonCenterOfChartLifts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometryCondition

open NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_of_v_eq_one (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : O) (h : Vp.v x = 1) : IsUnit x := by
  have hx : x ∣ 1 := Vp.dvd_of_le 1 x (by rw [h, Vp.v.map_one])
  exact isUnit_of_dvd_one hx

theorem span_singleton_eq_of_v_eq (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (a b : O) (h : Vp.v a = Vp.v b) :
    Ideal.span {a} = Ideal.span {b} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact Vp.dvd_of_le a b h.le
  · rw [Ideal.span_singleton_le_span_singleton]
    exact Vp.dvd_of_le b a h.ge

theorem v_eq_one_of_sub_mem_span (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (a b f : O) (hb : Vp.v b = 1) (hf : Vp.v f < 1)
    (h : a - b ∈ Ideal.span {f}) : Vp.v a = 1 := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  have hlt : Vp.v (t * f) < Vp.v b := by
    rw [Vp.v.map_mul, hb]
    calc Vp.v t * Vp.v f ≤ 1 * Vp.v f := mul_le_mul_of_nonneg_right (Vp.le_one t) zero_le
      _ < 1 := by rw [one_mul]; exact hf
  have hab : a = t * f + b := by rw [ht]; ring
  rw [hab, Valuation.map_add_eq_of_lt_right _ hlt, hb]

theorem pow_mul_sub_sum_mul_mem_of_sub_mem {ι : Type*} [Fintype ι] (I : Ideal O) (a a' x : O) (b b' y : ι → O) (m : ℕ)
    (ha : a - a' ∈ I) (hb : ∀ c, b c - b' c ∈ I) (h : a ^ m * x - ∑ c, b c * y c ∈ I) :
    a' ^ m * x - ∑ c, b' c * y c ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  have ha' : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a' := Ideal.Quotient.eq.mpr ha
  have hb' : ∀ c, Ideal.Quotient.mk I (b c) = Ideal.Quotient.mk I (b' c) :=
    fun c => Ideal.Quotient.eq.mpr (hb c)
  simp only [map_sub, map_mul, map_pow, map_sum] at h ⊢
  simpa [ha', hb'] using h

theorem v_constantCoeff_eq_one_of_mk_eq (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) {d s : S}
    (h : (Ideal.Quotient.mk _ d : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.QuotientPMonomial p C) = Ideal.Quotient.mk _ s)
    (hs : Vp.v (WittVector.constantCoeff (j s)) = 1) : Vp.v (WittVector.constantCoeff (j d)) = 1 := by
  refine v_eq_one_of_sub_mem_span Vp _ _ (∏ i, τ i ^ C.α i) hs hj.2.2 ?_
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq.1 h)
  have hx : (∏ i, τ i ^ C.α i) ∣ WittVector.constantCoeff (j (∏ i, C.coord i ^ C.α i)) := by
    rw [map_prod, map_prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, -, hw⟩ := hj.1 i hi
      rw [map_pow, map_pow, hw, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
      exact pow_dvd_pow_of_dvd (Dvd.intro _ rfl) _
    · simp [C.α_zero i hi]
  rw [← map_sub, ← map_sub, ← hab, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast,
    CharP.cast_eq_zero, mul_zero, zero_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 hx)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometryCondition
