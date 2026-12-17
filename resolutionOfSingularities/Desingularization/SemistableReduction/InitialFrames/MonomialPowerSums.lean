import Desingularization.SemistableReduction.InitialFrames.BoundedSeriesCompletion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesFields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {N : Type u} [NormedField N] [IsUltrametricDist N]
  {p : ℕ} [hp : Fact p.Prime] [CharP N p]

noncomputable def exponentOfFin (J : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (J m : ℕ)

lemma exponentOfFin_apply (J : σ → Fin p) (m : σ) : exponentOfFin J m = J m := by simp [exponentOfFin]

lemma pow_char_eq_map_frobenius_expand (g : MvPowerSeries σ N) :
    g ^ p = map (frobenius N p) (expand p hp.out.ne_zero g) := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  exact (map_frobenius_expand p _).symm

lemma coeff_smul_pow_char (g : MvPowerSeries σ N) (K' : σ →₀ ℕ) : coeff (p • K') (g ^ p) = coeff K' g ^ p := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_char_eq_zero_of_not_dvd (g : MvPowerSeries σ N) {K : σ →₀ ℕ} {m : σ} (h : ¬ p ∣ K m) :
    coeff K (g ^ p) = 0 := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma eq_of_lt_of_dvd_add_mul_sub {a b c : ℕ} (ha : a < p) (hb : b < p) (hle : a ≤ b + p * c) (hd : p ∣ b + p * c - a) :
    a = b := by
  obtain ⟨e, he⟩ := hd
  have h1 : b + p * c = a + p * e := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left] at h2
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, eq_comm] at h2

lemma coeff_exponentOfFin_add_smul_monomial_mul_pow (J J' : σ → Fin p) (K' : σ →₀ ℕ) (g : MvPowerSeries σ N) :
    coeff (exponentOfFin J' + p • K') (monomial (exponentOfFin J) (1 : N) * g ^ p) = if J = J' then coeff K' g ^ p else 0 := by
  classical
  rw [coeff_monomial_mul]
  by_cases hJ : J = J'
  · subst hJ
    rw [if_pos le_self_add, if_pos rfl, add_tsub_cancel_left, one_mul, coeff_smul_pow_char]
  · rw [if_neg hJ]
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Function.ne_iff.1 hJ
      rw [coeff_pow_char_eq_zero_of_not_dvd (m := m), mul_zero]
      intro hd
      apply hm
      have hle' := hle m
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        exponentOfFin_apply] at hle'
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, exponentOfFin_apply] at hd
      exact Fin.ext (eq_of_lt_of_dvd_add_mul_sub (J m).2 (J' m).2 hle' hd)
    · rfl

def digitsMod (K : σ →₀ ℕ) : σ → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def exponentDiv (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) K

lemma exponentOfFin_digitsMod_add_smul_exponentDiv (K : σ →₀ ℕ) : exponentOfFin (digitsMod (p := p) K) + p • exponentDiv (p := p) K = K := by
  ext m
  simp [exponentOfFin_apply, digitsMod, exponentDiv, Nat.mod_add_div]

end

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

def constMonomial (u : τ → N) (I : τ → Fin p) : N := ∏ i, u i ^ (I i : ℕ)

noncomputable def sumMonomialPow (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) :
    MvPowerSeries σ N :=
  ∑ I, ∑ J, C (constMonomial u I) * (monomial (exponentOfFin J) (1 : N) * f I J ^ p)

lemma coeff_exponentOfFin_add_smul_sumMonomialPow (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (J' : σ → Fin p)
    (K' : σ →₀ ℕ) : coeff (exponentOfFin J' + p • K') (sumMonomialPow u f) = ∑ I, constMonomial u I * coeff K' (f I J') ^ p := by
  simp only [sumMonomialPow, map_sum, coeff_C_mul, coeff_exponentOfFin_add_smul_monomial_mul_pow]
  simp [mul_ite, Finset.sum_ite_eq']

lemma le_rpow_inv_of_pow_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ p ≤ B) :
    a ≤ B ^ ((p : ℝ)⁻¹) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hB _) hp0, Real.rpow_inv_natCast_pow hB hp0]
  exact h

lemma isBdd_and_supNorm_pow_le_sumMonomialPow {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (hS : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumMonomialPow u f))
    (I₀ : τ → Fin p) (J₀ : σ → Fin p) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I₀ J₀) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialPow u f) := by
  have hc : ∀ K', ‖coeff K' (f I₀ J₀)‖ ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialPow u f) := by
    intro K'
    have h1 := (hu.2 (fun I => coeff K' (f I J₀)) I₀).1
    have h3 : ‖∑ I, constMonomial u I * coeff K' (f I J₀) ^ p‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialPow u f) := by
      rw [← coeff_exponentOfFin_add_smul_sumMonomialPow]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hS _
    exact h1.trans h3
  have hB := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (sumMonomialPow u f)
  have hle : ∀ K', ‖coeff K' (f I₀ J₀)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialPow u f) ^ ((p : ℝ)⁻¹) := fun K' =>
    le_rpow_inv_of_pow_le (norm_nonneg _) hB (hc K')
  refine ⟨⟨_, hle⟩, ?_⟩
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Real.rpow_nonneg hB _) hle
  calc Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ^ p ≤ (Desingularization.NonarchimedeanAnalysis.supNorm (sumMonomialPow u f) ^ ((p : ℝ)⁻¹)) ^ p :=
        pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) h2 p
    _ = _ := Real.rpow_inv_natCast_pow hB hp.out.ne_zero

lemma exists_eq_sumMonomialPow_of_isBdd {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (F : MvPowerSeries σ N) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    ∃ f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N, (∀ I J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I J)) ∧ F = sumMonomialPow u f := by
  choose a ha using hu.1
  let f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N :=
    fun I J K' => a (coeff (exponentOfFin J + p • K') F) I
  have hS : F = sumMonomialPow u f := by
    ext K
    rw [← exponentOfFin_digitsMod_add_smul_exponentDiv (p := p) K, coeff_exponentOfFin_add_smul_sumMonomialPow]
    exact ha _
  refine ⟨f, fun I J => ?_, hS⟩
  exact (isBdd_and_supNorm_pow_le_sumMonomialPow hu f (hS ▸ hF) I J).1

lemma isBdd_monomial (n : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial n (1 : N)) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun K => ?_
  rw [coeff_monomial]; split_ifs <;> simp

lemma isBdd_sumMonomialPow (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N)
    (hf : ∀ I J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I J)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumMonomialPow u f) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => ?_
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_monomial _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hf I J) p))

end
end Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesFields
