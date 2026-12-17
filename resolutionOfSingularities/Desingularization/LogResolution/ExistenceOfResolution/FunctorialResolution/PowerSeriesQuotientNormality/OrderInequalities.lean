import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Order
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order {f g : MvPowerSeries (Fin n) A} {k : ℕ∞} (hf : k ≤ f.order) (hg : k ≤ g.order) :
    k ≤ (f - g).order :=
  le_order fun d hd => by
    rw [map_sub, coeff_of_lt_order (lt_of_lt_of_le hd hf), coeff_of_lt_order (lt_of_lt_of_le hd hg), sub_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_mul_left_of_le_order {f g : MvPowerSeries (Fin n) A} {k : ℕ∞} (hg : k ≤ g.order) : k ≤ (f * g).order :=
  le_trans (le_trans hg le_add_self) le_order_mul

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.eq_zero_of_forall_le_order {f : MvPowerSeries (Fin n) A} (h : ∀ N : ℕ, (N : ℕ∞) ≤ f.order) : f = 0 := by
  rw [← order_eq_top_iff]
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  have := h (m + 1)
  rw [← hm] at this
  norm_cast at this
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_le_order_mul [IsDomain A] {F h : MvPowerSeries (Fin n) A} (hF : constantCoeff F ≠ 0) {k : ℕ}
    (hk : (k : ℕ∞) ≤ (F * h).order) : (k : ℕ∞) ≤ h.order := by
  classical
  apply nat_le_order
  suffices H : ∀ m, m < k → ∀ d : Fin n →₀ ℕ, Finsupp.degree d = m → coeff d h = 0 from
    fun d hd => H _ hd d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm d hd
    have h1 : coeff d (F * h) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (by rw [hd]; exact_mod_cast hm) hk)
    rw [coeff_mul, Finset.sum_eq_single ((0 : Fin n →₀ ℕ), d)] at h1
    · rw [coeff_zero_eq_constantCoeff_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_left hF
    · rintro ⟨p1, p2⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp
      dsimp only at hp
      have hp1 : p1 ≠ 0 := by
        rintro rfl
        simp only [zero_add] at hp
        exact hne (by rw [hp])
      have hdeg : Finsupp.degree p2 < m := by
        rw [← hd, ← hp, map_add]
        have : Finsupp.degree p1 ≠ 0 := fun h0 => hp1 ((Finsupp.degree_eq_zero_iff p1).1 h0)
        omega
      rw [ih _ hdeg (lt_trans hdeg hm) p2 rfl, mul_zero]
    · intro hn
      exact absurd (by simp) hn

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_limit_of_cauchy (f : ℕ → MvPowerSeries (Fin n) A) (hf : ∀ N : ℕ, (N : ℕ∞) ≤ (f (N + 1) - f N).order) :
    ∃ g : MvPowerSeries (Fin n) A, ∀ N : ℕ, (N : ℕ∞) ≤ (g - f N).order := by
  have key : ∀ d : Fin n →₀ ℕ, ∀ M, Finsupp.degree d < M →
      coeff d (f M) = coeff d (f (Finsupp.degree d + 1)) := by
    intro d M hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hM with h | h
      · rw [← ih h]
        have := coeff_of_lt_order (f := f (M + 1) - f M) (d := d)
          (lt_of_lt_of_le (Nat.cast_lt.2 h) (hf M))
        rw [map_sub, sub_eq_zero] at this
        exact this
      · rw [h]
  let g : MvPowerSeries (Fin n) A := fun d => coeff d (f (Finsupp.degree d + 1))
  have hg : ∀ d, coeff d g = coeff d (f (Finsupp.degree d + 1)) := fun d => rfl
  refine ⟨g, fun N => nat_le_order fun d hd => ?_⟩
  rw [map_sub, hg, key d N hd, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.dvd_of_forall_le_order_sub_mul [IsDomain A] {F f : MvPowerSeries (Fin n) A} (hF : constantCoeff F ≠ 0)
    (h : ∀ N : ℕ, ∃ q, (N : ℕ∞) ≤ (f - F * q).order) : F ∣ f := by
  choose q hq using h
  have hc : ∀ N : ℕ, (N : ℕ∞) ≤ (q (N + 1) - q N).order := fun N => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_le_order_mul hF (by
    have e : F * (q (N + 1) - q N) = (f - F * q N) - (f - F * q (N + 1)) := by ring
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order (hq N) (le_trans (by exact_mod_cast Nat.le_succ N) (hq (N + 1))))
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_limit_of_cauchy q hc
  refine ⟨g, ?_⟩
  rw [← sub_eq_zero]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.eq_zero_of_forall_le_order fun N => ?_
  have e : f - F * g = (f - F * q N) - F * (g - q N) := by ring
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order (hq N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_mul_left_of_le_order (hg N))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
