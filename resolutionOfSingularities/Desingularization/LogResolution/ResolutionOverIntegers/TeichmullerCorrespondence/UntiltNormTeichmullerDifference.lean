import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem apply_sub_eq_max_of_apply_ne {R : Type*} [AddCommGroup R] (N : R → ℝ≥0)
    (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x) (x y : R)
    (h : N x ≠ N y) : N (x - y) = max (N x) (N y) := by
  have h1 : N (x - y) ≤ max (N x) (N y) := by
    rw [sub_eq_add_neg, ← hneg y]; exact hadd _ _
  have h2 : N x ≤ max (N (x - y)) (N y) := by simpa using hadd (x - y) y
  have h3 : N y ≤ max (N (x - y)) (N x) := by
    have := hadd (-(x - y)) x
    rw [hneg] at this
    simpa using this
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [max_eq_right hl.le] at h1 ⊢
    refine le_antisymm h1 ?_
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 hl)
  · rw [max_eq_left hl.le] at h1 ⊢
    refine le_antisymm h1 ?_
    rcases le_max_iff.1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 hl)

theorem max_mul_left_eq_of_max_eq (k U W E : ℝ≥0) (hk : k ≤ 1) (h : max U E = max W E) :
    max (k * U) E = max (k * W) E := by
  have key : ∀ X : ℝ≥0, max (k * X) E = max (k * max X E) E := by
    intro X
    rcases le_total X E with hXE | hXE
    · rw [max_eq_right hXE]
      apply le_antisymm
      · exact max_le (le_max_of_le_right ((by gcongr : k * X ≤ k * E).trans
          (mul_le_of_le_one_left (by positivity) hk))) (le_max_right _ _)
      · exact max_le (le_max_of_le_right (mul_le_of_le_one_left (by positivity) hk))
          (le_max_right _ _)
    · rw [max_eq_left hXE]
  rw [key U, h, ← key W]

theorem exists_eq_p_mul_of_constantCoeff_eq_zero (x : WittVector p O) (h : WittVector.constantCoeff x = 0) :
    ∃ y : WittVector p O, x = (p : WittVector p O) * y := by
  have hx : x ∈ Ideal.span {(p : WittVector p O)} :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).2 h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
  exact ⟨y, by rw [← hy, mul_comm]⟩

variable (V : PerfectCompleteValuation p O)

theorem max_untiltNorm_eq_of_untiltNorm_sub_le (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) (E : ℝ≥0)
    (h : untiltNorm V ξ (x - y) ≤ E) : max (untiltNorm V ξ x) E = max (untiltNorm V ξ y) E := by
  have hadd := (hN ξ hξ).2.2.1
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have := hadd (y - x) x
    rw [sub_add_cancel, ChartDistanceUltrametric.untiltNorm_sub_comm V hN hξ] at this
    exact this.trans (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))

theorem max_untiltNorm_teichmuller_sub_one_eq (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (u : O) :
    max (untiltNorm V ξ (WittVector.teichmuller p u - 1)) (untiltNorm V ξ (p : WittVector p O)) =
      max (V.v (u - 1)) (untiltNorm V ξ (p : WittVector p O)) := by
  rw [← (hN ξ hξ).1 (u - 1)]
  apply max_untiltNorm_eq_of_untiltNorm_sub_le V hN hξ
  obtain ⟨y, hy⟩ := exists_eq_p_mul_of_constantCoeff_eq_zero
    (WittVector.teichmuller p u - 1 - WittVector.teichmuller p (u - 1)) (by
    simp only [map_sub, map_one]
    simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero])
  rw [hy, (hN ξ hξ).2.1]
  exact mul_le_of_le_one_right (by positivity) ((hN ξ hξ).2.2.2.2.2.1 y)

theorem untiltNorm_zero (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ 0 = 0 :=
  ((hN ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)

theorem max_untiltNorm_teichmuller_sub_div_eq (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (a b c : O)
    (hc : 0 < V.v c) (hbc : V.v b ≤ V.v c) :
    max (untiltNorm V ξ (WittVector.teichmuller p a - WittVector.teichmuller p b) / V.v c)
        (untiltNorm V ξ (p : WittVector p O)) =
      max (V.v (a - b) / V.v c) (untiltNorm V ξ (p : WittVector p O)) := by
  have hT := (hN ξ hξ).1
  by_cases hab : V.v a = V.v b
  · by_cases hb0 : b = 0
    · subst hb0
      have ha : a = 0 := V.eq_zero _ (by rw [hab, map_zero])
      subst ha
      simp [untiltNorm_zero V hN hξ]
    · obtain ⟨u, hu⟩ := V.dvd_of_le a b hab.le
      subst hu
      have e1 : WittVector.teichmuller p (b * u) - WittVector.teichmuller p b =
          WittVector.teichmuller p b * (WittVector.teichmuller p u - 1) := by
        rw [map_mul]; ring
      have e2 : b * u - b = b * (u - 1) := by ring
      rw [e1, e2, (hN ξ hξ).2.1, hT, map_mul, mul_div_right_comm, mul_div_right_comm]
      exact max_mul_left_eq_of_max_eq _ _ _ _ (div_le_one_of_le₀ hbc (by positivity)) (max_untiltNorm_teichmuller_sub_one_eq V hN hξ u)
  · have hN' : untiltNorm V ξ (WittVector.teichmuller p a) ≠
        untiltNorm V ξ (WittVector.teichmuller p b) := by rwa [hT, hT]
    rw [apply_sub_eq_max_of_apply_ne (untiltNorm V ξ) (hN ξ hξ).2.2.1 (ChartDistanceUltrametric.untiltNorm_neg V hN hξ) _ _ hN', hT, hT,
      apply_sub_eq_max_of_apply_ne V.v (fun x y => V.v.map_add x y) (fun x => V.v.map_neg x) a b hab]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist
