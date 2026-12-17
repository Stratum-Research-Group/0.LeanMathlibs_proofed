import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Trunc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_ne_zero_valuation_lt_one_mem_span (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) (hε : ∀ i, V.v (ε i) < 1) :
    ∃ ϖ : O, ϖ ≠ 0 ∧ V.v ϖ < 1 ∧
      ∀ i, WittVector.teichmuller p (ε i) ∈ Ideal.span {WittVector.teichmuller p ϖ} := by
  have hrad : ballRadius V ε < 1 := by
    unfold ballRadius
    rw [Finset.sup_lt_iff (by simp)]
    intro i _
    exact hε i
  have hpos : (0 : ℝ≥0) < max (ballRadius V ε) (1/2) := lt_max_of_lt_right (by norm_num)
  have hle : max (ballRadius V ε) (1/2) ≤ 1 := max_le hrad.le (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val _ hpos hle
  refine ⟨ϖ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hϖ
    exact hpos.ne hϖ
  · rw [hϖ]
    exact max_lt hrad (by norm_num)
  · intro i
    have h1 : V.v (ε i) ≤ V.v ϖ := by
      rw [hϖ]
      exact le_max_of_le_left (Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i))
    obtain ⟨c, hc⟩ := V.dvd_of_le _ _ h1
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

open MvPowerSeries.WithPiTopology in
theorem existsBallPoint_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hW : WittIsAdicComplete V) (n : ℕ) : ExistsBallPoint V n := by
  intro ε hε
  obtain ⟨ϖ, h0, h1, hmem⟩ := exists_ne_zero_valuation_lt_one_mem_span V ε hε
  let _ : WithIdeal (WittVector p O) := ⟨Ideal.span {WittVector.teichmuller p ϖ}⟩
  have hI : IsAdic (WithIdeal.i : Ideal (WittVector p O)) := rfl
  obtain ⟨hc, ht⟩ := (hI.isAdicComplete_iff).mp (hW ϖ h0 h1)
  have ha : MvPowerSeries.HasEval (fun i => WittVector.teichmuller p (ε i)) := by
    refine ⟨fun i => ?_, by simp⟩
    show Filter.Tendsto _ _ _
    rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
    intro k _
    rw [Filter.eventually_atTop]
    exact ⟨k, fun m hm => Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (hmem i) m)⟩
  refine ⟨MvPowerSeries.aeval ha, fun i => hε i, fun i => ?_⟩
  rw [← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPolynomial.aeval_X]

theorem exists_eq_sum_X_pow_mul_of_coeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (g : MvPowerSeries (Fin n) R) (N : ℕ)
    (hg : ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ N) → MvPowerSeries.coeff m g = 0) :
    ∃ q : Fin n → MvPowerSeries (Fin n) R,
      g = ∑ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) R) ^ (N + 1) * q i := by
  classical
  let P : Fin n → MvPowerSeries (Fin n) R := fun i m =>
    if N < m i ∧ ∀ j < i, m j ≤ N then MvPowerSeries.coeff m g else 0
  have hP : ∀ i m, MvPowerSeries.coeff m (P i) =
      if N < m i ∧ ∀ j < i, m j ≤ N then MvPowerSeries.coeff m g else 0 := fun _ _ => rfl
  have hdvd : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) R) ^ (N + 1) ∣ P i := by
    intro i
    rw [MvPowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [hP, if_neg]
    rintro ⟨h1, -⟩
    omega
  choose q hq using hdvd
  refine ⟨q, ?_⟩
  rw [← Finset.sum_congr rfl (fun i _ => hq i)]
  ext m
  rw [show (MvPowerSeries.coeff m) (Finset.univ.sum P) = ∑ i, MvPowerSeries.coeff m (P i) from
    map_sum _ _ _]
  by_cases hall : ∀ i, m i ≤ N
  · rw [hg m hall, Finset.sum_eq_zero]
    intro i _
    rw [hP, if_neg]
    rintro ⟨h1, -⟩
    exact absurd (hall i) (by omega)
  · push Not at hall
    obtain ⟨i0, hi0, hmin⟩ := WellFounded.has_min wellFounded_lt {i | N < m i} hall
    have hmin' : ∀ j < i0, m j ≤ N := fun j hj => by
      by_contra h
      exact hmin j (by simp only [Set.mem_ofPred_eq]; omega) hj
    rw [Finset.sum_eq_single i0]
    · rw [hP, if_pos ⟨hi0, hmin'⟩]
    · intro j _ hj
      rw [hP, if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact hmin j h1 h
      · have := h2 i0 h
        simp only [Set.mem_ofPred_eq] at hi0
        omega
    · intro h
      exact absurd (Finset.mem_univ i0) h

theorem map_coe_mvPolynomial_eq {n : ℕ}
    (ψ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hX : ∀ i, ψ (MvPowerSeries.X i) = ψ' (MvPowerSeries.X i))
    (P : MvPolynomial (Fin n) (WittVector p O)) :
    ψ (P : MvPowerSeries (Fin n) (WittVector p O)) =
      ψ' (P : MvPowerSeries (Fin n) (WittVector p O)) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, map_add, hP, hQ]
  | mul_X P i h => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, h, hX i]

theorem map_mem_pow_of_coeff_eq_zero {n : ℕ} (I : Ideal (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hX : ∀ i, ψ (MvPowerSeries.X i) ∈ I) (g : MvPowerSeries (Fin n) (WittVector p O)) (N : ℕ)
    (hg : ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ N) → MvPowerSeries.coeff m g = 0) :
    ψ g ∈ I ^ (N + 1) := by
  obtain ⟨q, rfl⟩ := exists_eq_sum_X_pow_mul_of_coeff_eq_zero g N hg
  rw [map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hX i) _)

theorem ballPointUnique_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hW : WittIsAdicComplete V) (n : ℕ) : BallPointUnique V n := by
  classical
  intro ε ψ ψ' h h'
  obtain ⟨ϖ, h0, h1, hmem⟩ := exists_ne_zero_valuation_lt_one_mem_span V ε h.1
  have hX : ∀ i, ψ (MvPowerSeries.X i) = ψ' (MvPowerSeries.X i) := fun i => by
    rw [h.2 i, h'.2 i]
  refine AlgHom.ext fun f => ?_
  rw [← sub_eq_zero]
  refine (hW ϖ h0 h1).toIsHausdorff.haus' _ fun N => ?_
  simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N
  let T : MvPowerSeries (Fin n) (WittVector p O) :=
    (MvPowerSeries.trunc' (WittVector p O) b f : MvPolynomial (Fin n) (WittVector p O))
  have hg : ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ N) → MvPowerSeries.coeff m (f - T) = 0 := by
    intro m hm
    have hmb : m ≤ b := fun i => by simpa [b] using hm i
    simp [T, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc', hmb]
  have e : ψ f - ψ' f = ψ (f - T) - ψ' (f - T) := by
    rw [map_sub, map_sub, map_coe_mvPolynomial_eq ψ ψ' hX]
    ring
  rw [e]
  refine Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.sub_mem _ ?_ ?_)
  · exact map_mem_pow_of_coeff_eq_zero _ ψ (fun i => by rw [h.2 i]; exact hmem i) _ N hg
  · exact map_mem_pow_of_coeff_eq_zero _ ψ' (fun i => by rw [h'.2 i]; exact hmem i) _ N hg

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointEvaluation

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsBallPoint_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hW : WittIsAdicComplete V) (n : ℕ) : ExistsBallPoint V n :=
  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointEvaluation.existsBallPoint_of_wittIsAdicComplete V hW n

theorem ballPointUnique_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hW : WittIsAdicComplete V) (n : ℕ) : BallPointUnique V n :=
  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointEvaluation.ballPointUnique_of_wittIsAdicComplete V hW n

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
