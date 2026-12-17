import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel

open scoped Pointwise

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p]

theorem p_pow_dvd_iff_coeff_eq_zero (w : WittVector p R) (M : ℕ) :
    (p : WittVector p R) ^ M ∣ w ↔ ∀ m, m < M → w.coeff m = 0 := by
  rw [← Ideal.mem_span_singleton]
  exact WittVector.mem_span_p_pow_iff_le_coeff_eq_zero w M

theorem p_pow_dvd_sub_iff_coeff_eq (v w : WittVector p R) (M : ℕ) :
    (p : WittVector p R) ^ M ∣ v - w ↔ ∀ m, m < M → v.coeff m = w.coeff m := by
  rw [p_pow_dvd_iff_coeff_eq_zero]
  exact (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero (x := v) (y := w) (n := M)).symm

theorem p_pow_dvd_partialSum_sub (c : ℕ → WittVector p R) {k M : ℕ} (h : k ≤ M) :
    (p : WittVector p R) ^ k ∣ (∑ n ∈ Finset.range M, c n * (p : WittVector p R) ^ n)
      - ∑ n ∈ Finset.range k, c n * (p : WittVector p R) ^ n := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    exact dvd_add ih (Dvd.dvd.mul_left (pow_dvd_pow _ hM) _)

end

theorem wittVector_p_regular_and_dvd_iff : WittVectorPRegularAndDvdIff.{u} := by
  intro p _ R _ _ _ w
  refine ⟨fun h => WittVector.eq_zero_of_p_mul_eq_zero w (by rw [mul_comm]; exact h), ?_⟩
  rw [← Ideal.mem_span_singleton]
  exact WittVector.mem_span_p_iff_coeff_zero_eq_zero w

theorem wittVector_pAdic_separated_complete : WittVectorPAdicSeparatedComplete.{u} := by
  intro p _ R _ _ _
  refine ⟨fun w h => ?_, fun c => ?_⟩
  · ext n
    simpa using (p_pow_dvd_iff_coeff_eq_zero w (n + 1)).1 (h (n + 1)) n (Nat.lt_succ_self n)
  · refine ⟨WittVector.mk p fun n =>
      (∑ i ∈ Finset.range (n + 1), c i * (p : WittVector p R) ^ i).coeff n, fun M => ?_⟩
    rw [p_pow_dvd_sub_iff_coeff_eq]
    intro m hm
    rw [WittVector.coeff_mk]
    exact ((p_pow_dvd_sub_iff_coeff_eq _ _ (m + 1)).1 (p_pow_dvd_partialSum_sub c (Nat.succ_le_of_lt hm)) m
      (Nat.lt_succ_self m)).symm

theorem teichmullerExpansion_existsUnique : TeichmullerExpansionExistsUnique.{u} := by
  intro p _ R _ _ _ w
  refine ⟨fun n => ((_root_.frobeniusEquiv R p).symm ^ n) (w.coeff n), ?_, ?_⟩
  · intro M
    rcases M with _ | n
    · simp
    · have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w n
      have e : Finset.range (n + 1) = Finset.Iic n := by
        ext i; simp
      rw [e]; exact h
  · intro b hb
    set a : ℕ → R := fun n => ((_root_.frobeniusEquiv R p).symm ^ n) (w.coeff n) with ha
    have hA : ∀ M : ℕ, (p : WittVector p R) ^ M ∣ w - ∑ n ∈ Finset.range M,
        WittVector.teichmuller p (a n) * (p : WittVector p R) ^ n := by
      intro M
      rcases M with _ | n
      · simp
      · have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w n
        have e : Finset.range (n + 1) = Finset.Iic n := by
          ext i; simp
        rw [e]; exact h
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := dvd_sub (hA (n + 1)) (hb (n + 1))
      rw [sub_sub_sub_cancel_left, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun i hi => by rw [ih i (Finset.mem_range.1 hi)]),
        add_sub_add_left_eq_sub] at h1
      have h2 := (p_pow_dvd_sub_iff_coeff_eq _ _ (n + 1)).1 h1 n (Nat.lt_succ_self n)
      rw [WittVector.teichmuller_mul_pow_coeff, WittVector.teichmuller_mul_pow_coeff] at h2
      exact (iterateFrobeniusEquiv R p n).injective (by
        simpa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] using h2)

theorem teichmuller_add_dvd : TeichmullerAddDvd.{u} := by
  intro p _ R _ _ _ a b
  have h : ∀ x : WittVector p R, x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  constructor
  · rw [(wittVector_p_regular_and_dvd_iff p R _).2, h, map_sub, map_add, ← h, ← h, ← h, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]
  · rw [(wittVector_p_regular_and_dvd_iff p R _).2, h, map_sub, map_sub, ← h, ← h, ← h, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]

end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
