import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TranscendenceDegreeBound

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

def ValuesIndependentModBase (F : Type u) {L : Type u} [Field F] [Field L] [Algebra F L] (w : Valuation L ℝ≥0) {r : ℕ} (ε : Fin r → L) : Prop :=
  (∀ i, ε i ≠ 0) ∧ ∀ (γ : F) (n : Fin r → ℤ), w (algebraMap F L γ * ∏ i, ε i ^ n i) = 1 → n = 0

theorem ValuesIndependentModBase.algebraicIndependent {F L : Type u} [Field F] [Field L] [Algebra F L] {w : Valuation L ℝ≥0} {r : ℕ} {ε : Fin r → L}
    (h : ValuesIndependentModBase F w ε) : AlgebraicIndependent F ε := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.2 hne
  set T : (Fin r →₀ ℕ) → L := fun d => algebraMap F L (p.coeff d) * ∏ i, ε i ^ d i with hT
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image p.support (fun d => w (T d)) hsupp
  have hTne : ∀ d ∈ p.support, T d ≠ 0 := by
    intro d hd
    have h0 : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
    exact mul_ne_zero (by simpa using h0) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h.1 i))
  have hsum : w (∑ d ∈ p.support, T d) = w (T d₀) := by
    apply Valuation.map_sum_eq_of_lt w hd₀
    intro d hd
    have hd1 : d ∈ p.support := (Finset.mem_sdiff.1 hd).1
    have hd2 : d ≠ d₀ := by simpa using (Finset.mem_sdiff.1 hd).2
    refine lt_of_le_of_ne (hmax d hd1) fun heq => hd2 ?_
    have h1 : w (algebraMap F L (p.coeff d / p.coeff d₀) * ∏ i, ε i ^ ((d i : ℤ) - (d₀ i : ℤ))) = 1 := by
      have h2 : algebraMap F L (p.coeff d / p.coeff d₀) * ∏ i, ε i ^ ((d i : ℤ) - (d₀ i : ℤ)) = T d / T d₀ := by
        have h3 : ∀ i, ε i ^ ((d i : ℤ) - (d₀ i : ℤ)) = ε i ^ d i / ε i ^ d₀ i := fun i => by
          rw [zpow_sub₀ (h.1 i), zpow_natCast, zpow_natCast]
        simp only [hT, map_div₀, h3, Finset.prod_div_distrib]
        rw [div_mul_div_comm]
      rw [h2, map_div₀, heq, div_self]
      exact (Valuation.ne_zero_iff w).2 (hTne d₀ hd₀)
    have h2 := h.2 _ _ h1
    ext i
    have h4 := congrFun h2 i
    simp only [Pi.zero_apply] at h4
    omega
  have h5 : MvPolynomial.aeval ε p = ∑ d ∈ p.support, T d := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [hp] at h5
  rw [← h5, map_zero] at hsum
  exact (Valuation.ne_zero_iff w).2 (hTne d₀ hd₀) hsum.symm

theorem abhyankarValueGroupFinite : AbhyankarValueGroupFinite.{u} := by
  classical
  intro F L _ _ _ w t ht
  let P : ℕ → Prop := fun r => ∃ ε : Fin r → L, ValuesIndependentModBase F w ε
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun γ n _ => Subsingleton.elim _ _⟩
  have hb : ∀ r, P r → r ≤ t.card := fun r ⟨ε, hε⟩ => le_card_of_algebraicIndependent t ht ε hε.algebraicIndependent
  obtain ⟨r, hPr, hPs⟩ : ∃ r, P r ∧ ¬ P (r + 1) :=
    ⟨Nat.findGreatest P t.card, Nat.findGreatest_spec (Nat.zero_le _) hP0, fun h => by
      have := Nat.le_findGreatest (hb _ h) h
      omega⟩
  obtain ⟨ε, hε⟩ := hPr
  have hinj : Function.Injective ε := hε.algebraicIndependent.injective
  refine ⟨Finset.univ.image ε, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hε.1 i
  intro f hf
  have hne : ∀ i, (Fin.cons f ε : Fin (r + 1) → L) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hf
    · intro j
      simpa using hε.1 j
  obtain ⟨γ, n, h1, hn⟩ : ∃ (γ : F) (n : Fin (r + 1) → ℤ),
      w (algebraMap F L γ * ∏ i, (Fin.cons f ε : Fin (r + 1) → L) i ^ n i) = 1 ∧ n ≠ 0 := by
    by_contra hcon
    exact hPs ⟨_, hne, fun γ n h1 => by_contra fun h2 => hcon ⟨γ, n, h1, h2⟩⟩
  rw [Fin.prod_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ] at h1
  have hn0 : n 0 ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, one_mul] at h1
    have h2 := hε.2 γ (fun i => n i.succ) h1
    apply hn
    funext i
    exact Fin.cases h0 (fun j => congrFun h2 j) i
  have hγ : algebraMap F L γ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  have hconv : ∀ m : Fin r → ℤ, ∏ x ∈ Finset.univ.image ε, x ^ (Function.extend ε m 0 x) = ∏ i, ε i ^ m i := by
    intro m
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    exact Finset.prod_congr rfl fun i _ => by rw [hinj.extend_apply]
  have hB : (∏ i, ε i ^ n i.succ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hε.1 i)
  have hA : f ^ n 0 ≠ 0 := zpow_ne_zero _ hf
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · refine ⟨(-n 0).toNat, γ, Function.extend ε (fun i => n i.succ) 0,
      (algebraMap F L γ * (f ^ n 0 * ∏ i, ε i ^ n i.succ))⁻¹, by omega, by rw [map_inv₀, h1, inv_one], ?_⟩
    rw [hconv, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
    generalize (∏ i, ε i ^ n i.succ) = B at hB ⊢
    generalize f ^ n 0 = A at hA ⊢
    field_simp
  · refine ⟨(n 0).toNat, γ⁻¹, Function.extend ε (fun i => - n i.succ) 0,
      algebraMap F L γ * (f ^ n 0 * ∏ i, ε i ^ n i.succ), by omega, h1, ?_⟩
    rw [hconv, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [zpow_neg, Finset.prod_inv_distrib, map_inv₀]
    generalize (∏ i, ε i ^ n i.succ) = B at hB ⊢
    generalize f ^ n 0 = A at hA ⊢
    field_simp

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
