import Foliation.AllRanks.Resolution.ChartRingGenerators

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

theorem radicalInChart_pow_mul_eq_algebraMap (f : M) (n : ℕ) (hmem : ci.toAdjoinRadicalAway f * ci.radicalInv ^ n ∈ ci.chartRing) :
    ci.radicalInChart ^ n * (⟨_, hmem⟩ : ci.chartRing) = algebraMap M ci.chartRing f := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  show ci.radical ^ n * (ci.toAdjoinRadicalAway f * ci.radicalInv ^ n) = algebraMap M ci.AdjoinRadicalAway f
  rw [mul_left_comm, ← mul_pow, BlowupChartGenerators.radical_mul_radicalInv, one_pow, mul_one]
  rfl

theorem chartRing_ringHom_ext_of_domain {Tq : Type*} [CommRing Tq] [IsDomain Tq] (p1 p2 : ci.chartRing →+* Tq)
    (hM : ∀ f, p1 (algebraMap M ci.chartRing f) = p2 (algebraMap M ci.chartRing f))
    (hs : p1 ci.radicalInChart = p2 ci.radicalInChart) (hs0 : p1 ci.radicalInChart ≠ 0) : p1 = p2 := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hs
    · have hmem : ci.toAdjoinRadicalAway q.1 * ci.radicalInv ^ q.2 ∈ ci.chartRing := by
        rw [← BlowupChartGenerators.radicalZpow_neg_natCast]
        exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, hq, rfl⟩)
      have key := radicalInChart_pow_mul_eq_algebraMap ci q.1 q.2 hmem
      have e1 := congrArg p1 key
      have e2 := congrArg p2 key
      rw [_root_.map_mul, _root_.map_pow] at e1 e2
      have h1 : p1 ci.radicalInChart ^ q.2 * p1 ⟨_, hmem⟩ = p1 ci.radicalInChart ^ q.2 * p2 ⟨_, hmem⟩ := by
        rw [e1, hs, e2]
        exact hM _
      have h2 := mul_left_cancel₀ (pow_ne_zero _ hs0) h1
      have e3 : (⟨ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)), Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, hq, rfl⟩)⟩ : ci.chartRing) =
          ⟨_, hmem⟩ := by
        apply Subtype.ext
        show ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) = ci.toAdjoinRadicalAway q.1 * ci.radicalInv ^ q.2
        rw [BlowupChartGenerators.radicalZpow_neg_natCast]
      rw [e3]
      exact h2
  | algebraMap a => exact hM a
  | add x y hx hy ihx ihy =>
    show p1 (⟨x, hx⟩ + ⟨y, hy⟩) = p2 (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [RingHom.map_add p1, RingHom.map_add p2, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    show p1 (⟨x, hx⟩ * ⟨y, hy⟩) = p2 (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [_root_.map_mul, _root_.map_mul, ihx, ihy]

theorem chartIdeal_le_ker (Δ : DerivationDatum M) {Tq : Type*} [CommRing Tq] [IsDomain Tq] (p1 : ci.chartRing →+* Tq)
    (hs0 : p1 ci.radicalInChart ≠ 0) (hR : ∀ f ∈ Δ.ideal, p1 (algebraMap M ci.chartRing f) = 0) : ci.chartIdeal Δ ≤ RingHom.ker p1 := by
  unfold BlowupChartData.chartIdeal
  rw [Ideal.span_le]
  rintro m ⟨f, hf, hm⟩
  have hmem : ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator ∈ ci.chartRing := by
    rw [← BlowupChartGenerators.radicalZpow_neg_natCast, ← hm]
    exact m.2
  have e : m = ⟨_, hmem⟩ := by
    apply Subtype.ext
    show (m : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator
    rw [hm, BlowupChartGenerators.radicalZpow_neg_natCast]
  have key := congrArg p1 (radicalInChart_pow_mul_eq_algebraMap ci f ci.denominator hmem)
  rw [_root_.map_mul, _root_.map_pow, hR f hf, ← e] at key
  show p1 m = 0
  exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hs0)

end Foliation.AllRanks.Global.Stages

end
