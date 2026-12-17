import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentExponentShift
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.MvPowerSeries.Evaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_eq_sum_X_mul_of_coeff_eq_zero {R : Type*} [CommRing R] {N : ℕ} (n : ℕ) (F : MvPowerSeries (Fin N) R)
    (hF : ∀ d : Fin N →₀ ℕ, ∑ i, d i < n + 1 → coeff d F = 0) :
    ∃ G : Fin N → MvPowerSeries (Fin N) R, F = ∑ i, X i * G i ∧
      ∀ i (d : Fin N →₀ ℕ), ∑ j, d j < n → coeff d (G i) = 0 := by
  classical
  let P : Fin N → MvPowerSeries (Fin N) R := fun i m =>
    if 0 < m i ∧ ∀ j < i, m j = 0 then coeff m F else 0
  have hP : ∀ i m, coeff m (P i) = if 0 < m i ∧ ∀ j < i, m j = 0 then coeff m F else 0 :=
    fun _ _ => rfl
  have hdvd : ∀ i, (X i : MvPowerSeries (Fin N) R) ∣ P i := by
    intro i; rw [X_dvd_iff]; intro m hm; rw [hP, if_neg]; rintro ⟨h1, -⟩; omega
  choose G hG using hdvd
  refine ⟨G, ?_, ?_⟩
  · rw [← Finset.sum_congr rfl (fun i _ => hG i)]
    ext m
    rw [show coeff m (Finset.univ.sum P) = ∑ i, coeff m (P i) from map_sum _ _ _]
    by_cases h0 : ∀ i, m i = 0
    · rw [hF m (by simp [h0]), Finset.sum_eq_zero]
      intro i _; rw [hP, if_neg]; rintro ⟨h1, -⟩; rw [h0 i] at h1; exact lt_irrefl _ h1
    · push Not at h0
      obtain ⟨i0, hi0, hmin⟩ := WellFounded.has_min wellFounded_lt {i | m i ≠ 0} h0
      have hmin' : ∀ j < i0, m j = 0 := fun j hj => by
        by_contra h; exact hmin j h hj
      rw [Finset.sum_eq_single i0]
      · rw [hP, if_pos ⟨Nat.pos_of_ne_zero hi0, hmin'⟩]
      · intro j _ hj
        rw [hP, if_neg]
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hj with h | h
        · exact hmin j (Nat.pos_iff_ne_zero.mp h1) h
        · exact hi0 (h2 i0 h)
      · intro h; exact absurd (Finset.mem_univ i0) h
  · intro i d hd
    have e : coeff (d + Finsupp.single i 1) (P i) = coeff d (G i) := by
      rw [hG i, mul_comm, X, coeff_add_mul_monomial, mul_one]
    rw [← e, hP]
    split_ifs with h
    · apply hF
      have : ∑ j, ((d + Finsupp.single i 1 : Fin N →₀ ℕ) j) = ∑ j, d j + 1 := by
        simp [Finset.sum_add_distrib, Finsupp.single_apply]
      omega
    · rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.v_le_sup_pow_of_coeff_eq_zero (V : PerfectCompleteValuation p O) {N : ℕ} (a : Fin N → O) (ψ : MvPowerSeries (Fin N) O →+* O)
    (hX : ∀ i, ψ (X i) = a i) : ∀ (n : ℕ) (F : MvPowerSeries (Fin N) O),
    (∀ d : Fin N →₀ ℕ, ∑ i, d i < n → coeff d F = 0) →
    V.v (ψ F) ≤ (Finset.univ.sup fun i => V.v (a i)) ^ n := by
  intro n
  induction n with
  | zero => intro F _; simpa using V.le_one _
  | succ n ih =>
    intro F hF
    obtain ⟨G, rfl, hG⟩ := exists_eq_sum_X_mul_of_coeff_eq_zero n F hF
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, hX, pow_succ']
    exact mul_le_mul' (Finset.le_sup (f := fun i => V.v (a i)) (Finset.mem_univ i)) (ih _ (hG i))

open MvPowerSeries.WithPiTopology in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval (V : PerfectCompleteValuation p O) {N : ℕ} (a : Fin N → O) (ha : ∀ i, V.v (a i) < 1) :
    ∃ ψ, IsPowerSeriesEval V a ψ := by
  have hsup : (Finset.univ.sup fun i => V.v (a i)) < 1 := by
    rw [Finset.sup_lt_iff (by norm_num)]; intro i _; exact ha i
  have hpos : (0 : ℝ≥0) < max (Finset.univ.sup fun i => V.v (a i)) (1 / 2) :=
    lt_max_of_lt_right (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val _ hpos (max_le hsup.le (by norm_num))
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact hpos.ne hϖ
  have h1 : V.v ϖ < 1 := by rw [hϖ]; exact max_lt hsup (by norm_num)
  have hmem : ∀ i, a i ∈ Ideal.span {ϖ} := fun i => by
    obtain ⟨c, hc⟩ := V.dvd_of_le (a i) ϖ (by
      rw [hϖ]; exact le_max_of_le_left (Finset.le_sup (f := fun i => V.v (a i)) (Finset.mem_univ i)))
    rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let _ : WithIdeal O := ⟨Ideal.span {ϖ}⟩
  have hI : IsAdic (WithIdeal.i : Ideal O) := rfl
  obtain ⟨hc, ht⟩ := (hI.isAdicComplete_iff).mp (V.complete ϖ h0 h1)
  have hae : MvPowerSeries.HasEval a := by
    refine ⟨fun i => ?_, by simp⟩
    show Filter.Tendsto _ _ _
    rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
    intro k _
    rw [Filter.eventually_atTop]
    exact ⟨k, fun m hm => Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (hmem i) m)⟩
  let ψ : MvPowerSeries (Fin N) O →+* O := (MvPowerSeries.aeval hae).toRingHom
  have hX : ∀ i, ψ (X i) = a i := fun i => by
    show MvPowerSeries.aeval hae (X i) = a i
    rw [← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPolynomial.aeval_X]
  refine ⟨ψ, hX, fun c => ?_, v_le_sup_pow_of_coeff_eq_zero V a ψ hX⟩
  show MvPowerSeries.aeval hae (C c) = c
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.v_le_of_v_coeff_le (V : PerfectCompleteValuation p O) {N : ℕ} (ψ : MvPowerSeries (Fin N) O →+* O)
    (hC : ∀ c, ψ (C c) = c) (F : MvPowerSeries (Fin N) O) (s : ℝ≥0) (hs0 : 0 < s) (hs : s ≤ 1)
    (hF : ∀ d, V.v (coeff d F) ≤ s) : V.v (ψ F) ≤ s := by
  obtain ⟨σ, hσ⟩ := V.exists_val s hs0 hs
  have : ∀ d, ∃ e, coeff d F = σ * e := fun d => V.dvd_of_le _ _ (hσ ▸ hF d)
  choose e he using this
  let E : MvPowerSeries (Fin N) O := fun d => e d
  have hFe : F = C σ * E := by
    ext d; rw [coeff_C_mul, he]; rfl
  rw [hFe, map_mul, hC, map_mul, hσ]
  exact mul_le_of_le_one_right zero_le (V.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.v_le_of_v_coeff_le_real (V : PerfectCompleteValuation p O) {N : ℕ} (ψ : MvPowerSeries (Fin N) O →+* O)
    (hC : ∀ c, ψ (C c) = c) (F : MvPowerSeries (Fin N) O) (g : ℝ)
    (hF : ∀ d, (V.v (coeff d F) : ℝ) ≤ g) : (V.v (ψ F) : ℝ) ≤ g := by
  by_cases h0 : F = 0
  · subst h0; rw [map_zero, map_zero]; simpa using (le_trans (by positivity) (hF 0))
  obtain ⟨d0, hd0⟩ : ∃ d, coeff d F ≠ 0 := by
    by_contra h; push Not at h; exact h0 (MvPowerSeries.ext h)
  have hpos : (0 : ℝ) < V.v (coeff d0 F) := by
    have : V.v (coeff d0 F) ≠ 0 := fun h => hd0 (V.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.mpr this
  have hg0 : 0 < g := lt_of_lt_of_le hpos (hF d0)
  let s : ℝ≥0 := ⟨min g 1, le_min hg0.le zero_le_one⟩
  have hs0 : 0 < s := by show (0 : ℝ) < min g 1; exact lt_min hg0 zero_lt_one
  have hs1 : s ≤ 1 := by show min g 1 ≤ 1; exact min_le_right _ _
  have key := v_le_of_v_coeff_le V ψ hC F s hs0 hs1 fun d => by
    show (V.v (coeff d F) : ℝ) ≤ min g 1
    exact le_min (hF d) (by exact_mod_cast V.le_one _)
  calc (V.v (ψ F) : ℝ) ≤ s := by exact_mod_cast key
    _ ≤ g := min_le_left _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
