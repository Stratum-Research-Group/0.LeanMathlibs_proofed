import LargeCharacteristic.LimitLemma.SemilinearExtension
import LargeCharacteristic.LimitLemma.SemilinearApprox

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} {S : Setting.{u} p n}

theorem semilinearExt_mem_varIdeal_pow_aux [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) (N : ℕ) :
    ∀ G : MvPowerSeries (Fin n) S.Oint,
      (∀ c : Fin n →₀ ℕ, c.degree < N * (n * (p ^ e - 1) + p ^ e) → coeff c G = 0) →
      ∀ t ∈ S.semilinearRing, S.semilinearExt e Ps (MvPowerSeries.map S.valO G * t) ∈
        AdicSubst.varIdeal (Fin n) S.K' ^ N := by
  induction N with
  | zero =>
    intro G _ t _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ N ih =>
    intro G hG t ht
    have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    obtain ⟨g, hGg, hgv⟩ := semilinearFrobenius_decomp (p ^ e)
      ((N + 1) * (n * (p ^ e - 1) + p ^ e)) (by
        rw [Fintype.card_fin, Nat.succ_mul]
        generalize N * (n * (p ^ e - 1) + p ^ e) = A
        generalize n * (p ^ e - 1) = B
        omega) G hG
    have hsplit : MvPowerSeries.map S.valO G * t =
        ∑ j, (X j : S.BB) ^ (p ^ e) * (MvPowerSeries.map S.valO (g j) * t) := by
      rw [hGg, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, map_X]
      ring
    have hmem : ∀ j, MvPowerSeries.map S.valO (g j) * t ∈ S.semilinearRing := fun j =>
      S.semilinearRing.mul_mem (S.semilinearRing_map_mem _) ht
    rw [hsplit, semilinearExt_sum hPs _ _ fun j _ =>
      S.semilinearRing.mul_mem (S.semilinearRing.pow_mem (S.semilinearRing_X_mem j) _) (hmem j)]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [semilinearExt_pow_mul hPs (S.semilinearRing_X_mem j) (hmem j), pow_succ']
    refine Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) (ih (g j) (fun c hc => ?_) t ht)
    apply hgv
    rw [Nat.succ_mul]
    generalize N * (n * (p ^ e - 1) + p ^ e) = A at hc ⊢
    generalize n * (p ^ e - 1) = B
    omega

theorem semilinearExt_mem_varIdeal_pow [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) (N : ℕ) {f : S.BB}
    (hf : f ∈ S.semilinearRing)
    (hfN : f ∈ AdicSubst.varIdeal (Fin n) S.K' ^ (N * (n * (p ^ e - 1) + p ^ e))) :
    S.semilinearExt e Ps f ∈ AdicSubst.varIdeal (Fin n) S.K' ^ N := by
  obtain ⟨m, u, hu⟩ := hf
  rw [semilinearSum_eq_map] at hu
  set G := S.semilinearShift (∑ i, C (S.semilinearBasis i ^ 1) *
    MvPowerSeries.map (algebraMap (PowerSeries S.k) S.Oint) (u i)) with hGdef
  have hG : ∀ c : Fin n →₀ ℕ, c.degree < N * (n * (p ^ e - 1) + p ^ e) → coeff c G = 0 := by
    intro c hc
    have h1 := congrArg (coeff c) hu
    rw [coeff_C_mul, AdicSubst.coeff_eq_zero_of_mem_varIdeal_pow hfN hc, mul_zero,
      coeff_map] at h1
    exact Subtype.ext h1.symm
  have hf' : f = MvPowerSeries.map S.valO G * C (S.semilinearLam⁻¹ ^ m) := by
    rw [← hu, mul_comm, ← mul_assoc, S.semilinearLam_inv_pow_mul m, one_mul]
  rw [hf']
  exact semilinearExt_mem_varIdeal_pow_aux hPs N G hG _ (S.semilinearRing_C_mem _)

theorem semilinearExt_mem_ideal [Fact p.Prime] (hw : ∀ i, 0 < S.centre.w i) {e : ℕ}
    {Ps : S.Lam →+ S.Lam} (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {a : ℝ}
    {f : S.BB} (hfT : f ∈ S.semilinearRing) (hfa : f ∈ S.centre.ideal a) :
    S.semilinearExt e Ps f ∈
      S.centre.ideal ((a - ((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i) / (p ^ e : ℕ)) := by
  classical
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  set a' : ℝ := (a - ((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i) / (p ^ e : ℕ) with ha'
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ j, μ ≤ S.centre.w j := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j0, hj0⟩ := Finite.exists_min S.centre.w
      exact ⟨S.centre.w j0, hw j0, hj0⟩
  have hwnn : ∀ j, 0 ≤ S.centre.w j := fun j => (hw j).le
  have hW0 : 0 ≤ ∑ j, S.centre.w j := Finset.sum_nonneg fun j _ => hwnn j
  set N : ℕ := ⌈(|a'| + ∑ j, S.centre.w j) / μ⌉₊ with hN
  have hNμ : |a'| + ∑ j, S.centre.w j ≤ N * μ := by
    have := Nat.le_ceil ((|a'| + ∑ j, S.centre.w j) / μ)
    rwa [div_le_iff₀ hμ0] at this
  have hD1 : 1 ≤ n * (p ^ e - 1) + p ^ e := by omega
  have hMμ : ∀ j, S.centre.w j ≤ ((N * (n * (p ^ e - 1) + p ^ e) : ℕ) : ℝ) * μ := by
    intro j
    have h1 : S.centre.w j ≤ ∑ j, S.centre.w j :=
      Finset.single_le_sum (fun j _ => hwnn j) (Finset.mem_univ j)
    have h2 : (N : ℝ) * μ ≤ ((N * (n * (p ^ e - 1) + p ^ e) : ℕ) : ℝ) * μ := by
      apply mul_le_mul_of_nonneg_right _ hμ0.le
      exact_mod_cast Nat.le_mul_of_pos_right N hD1
    have := abs_nonneg a'
    linarith
  have hvarI : ∀ K : ℕ, AdicSubst.varIdeal (Fin n) S.K' ^ K ≤ S.centre.ideal (K * μ) :=
    semilinearCentre_varIdeal_pow_le S.centre hμ0.le hμ
  obtain ⟨L, b, β, hβ, hrem⟩ :=
    semilinearApprox_exists S.centre hfa (N * (n * (p ^ e - 1) + p ^ e))
  set Yt : Fin n → S.BB := fun j => ((truncTotal (N * (n * (p ^ e - 1) + p ^ e))
    (S.centre.Y j) : MvPolynomial (Fin n) S.K') : S.BB) with hYt
  have hYtT : ∀ j, Yt j ∈ S.semilinearRing := fun j => S.semilinearRing_coe_mem _
  have hYtI : ∀ j, Yt j ∈ S.centre.ideal (S.centre.w j) := by
    intro j
    have h1 := AdicSubst.sub_truncTotal_mem (N * (n * (p ^ e - 1) + p ^ e)) (S.centre.Y j)
    have h2 : S.centre.Y j - Yt j ∈ S.centre.ideal (S.centre.w j) :=
      S.centre.ideal_antitone (hMμ j) (hvarI _ h1)
    have h3 := Ideal.sub_mem _ (S.centre.Y_mem_ideal j) h2
    rwa [sub_sub_cancel] at h3
  have htermT : ∀ l, ((b l : MvPolynomial (Fin n) S.K') : S.BB) * ∏ s, Yt s ^ (β l s) ∈
      S.semilinearRing := fun l =>
    S.semilinearRing.mul_mem (S.semilinearRing_coe_mem _)
      (S.semilinearRing.prod_mem fun s _ => S.semilinearRing.pow_mem (hYtT s) _)
  set r := f - ∑ l, ((b l : MvPolynomial (Fin n) S.K') : S.BB) * ∏ s, Yt s ^ (β l s) with hr
  have hrT : r ∈ S.semilinearRing :=
    S.semilinearRing.sub_mem hfT (S.semilinearRing.sum_mem fun l _ => htermT l)
  have hfsplit : f = ∑ l, ((b l : MvPolynomial (Fin n) S.K') : S.BB) * ∏ s, Yt s ^ (β l s) + r := by
    rw [hr]
    ring
  have hterm : ∀ l, ((b l : MvPolynomial (Fin n) S.K') : S.BB) * ∏ s, Yt s ^ (β l s) =
      (∏ s, Yt s ^ (β l s / p ^ e)) ^ (p ^ e) *
        (((b l : MvPolynomial (Fin n) S.K') : S.BB) * ∏ s, Yt s ^ (β l s % p ^ e)) := by
    intro l
    have hprod : ∏ s, Yt s ^ (β l s) =
        (∏ s, Yt s ^ (β l s / p ^ e)) ^ (p ^ e) * ∏ s, Yt s ^ (β l s % p ^ e) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (β l s / p ^ e) (p ^ e), Nat.div_add_mod]
    rw [hprod]
    ring
  rw [hfsplit, semilinearExt_add hPs (S.semilinearRing.sum_mem fun l _ => htermT l) hrT,
    semilinearExt_sum hPs _ _ fun l _ => htermT l]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun l _ => ?_) ?_
  · rw [hterm l, semilinearExt_pow_mul hPs
      (S.semilinearRing.prod_mem fun s _ => S.semilinearRing.pow_mem (hYtT s) _)
      (S.semilinearRing.mul_mem (S.semilinearRing_coe_mem _)
        (S.semilinearRing.prod_mem fun s _ => S.semilinearRing.pow_mem (hYtT s) _))]
    refine Ideal.mul_mem_right _ _ ?_
    refine S.centre.ideal_antitone ?_ (semilinearCentre_prod_pow_mem S.centre hYtI _)
    exact semilinearApprox_weight S.centre.w hwnn (p ^ e) hq (β l) (hβ l)
  · refine S.centre.ideal_antitone ?_ (hvarI N (semilinearExt_mem_varIdeal_pow hPs N hrT hrem))
    have := le_abs_self a'
    linarith

theorem semilinearExt_mem_idealL [Fact p.Prime] (hw : ∀ i, 0 < S.centre.w i) (e : ℕ)
    (Ps : S.Lam →+ S.Lam) (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {a : ℝ}
    {g : S.Lam} (hg : g ∈ S.idealL a) :
    Ps g ∈ S.idealL ((a - ((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i) / (p ^ e : ℕ)) := by
  rw [idealL, Ideal.mem_comap]
  rw [← semilinearExt_io hPs g]
  exact semilinearExt_mem_ideal hw hPs (S.semilinearRing_io_mem g) (Ideal.mem_comap.1 hg)

end Setting

end LimitLemma

end LargeCharacteristic

end
