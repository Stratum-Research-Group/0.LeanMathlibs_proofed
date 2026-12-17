import Desingularization.CompleteValuedFields.IntegralPerturbation
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma coeff_scaleExponent_comp_powSubst (hp : 1 ≤ p) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G) = coeff I G := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  rw [tsum_eq_single I]
  · rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_pos rfl, mul_one]
  · intro I' hI'
    rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_neg (fun h => hI' (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent_injective p a hp h).symm), mul_zero]

lemma scaleExponent_apply_self (I : Fin j →₀ ℕ) (hp : 1 ≤ p) : Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I a = p * I a := by
  simp [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.add_sub_one_mul_self_eq_mul hp]

lemma coeff_comp_powSubst_eq_zero_of_not_dvd (hp : 1 ≤ p) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {J : Fin j →₀ ℕ} (hJ : ¬ p ∣ J a) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G) = 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have : ∀ I, coeff I G * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) I) = 0 := fun I => by
    rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_neg, mul_zero]
    intro h; apply hJ; rw [h, scaleExponent_apply_self a I hp]; exact dvd_mul_right _ _
  simp [this]

noncomputable def exponentResiduePart (m : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I + Finsupp.single a m) F

lemma coeff_exponentResiduePart (m : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (exponentResiduePart (p := p) a m F) = coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I + Finsupp.single a m) F := rfl

lemma coeff_X_pow_mul_eq_ite (m : ℕ) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (J : Fin j →₀ ℕ) :
    coeff J ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * H) =
      if Finsupp.single a m ≤ J then coeff (J - Finsupp.single a m) H else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]

lemma eq_sum_X_pow_mul_exponentResiduePart (hp : 1 ≤ p) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    F = ∑ m ∈ Finset.range p, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (exponentResiduePart (p := p) a m F) := by
  classical
  ext J
  rw [map_sum]
  simp only [coeff_X_pow_mul_eq_ite]
  set r := J a % p
  set q := J a / p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hJ : J a = p * q + r := (Nat.div_add_mod (J a) p).symm
  rw [Finset.sum_eq_single r]
  · have hle : Finsupp.single a r ≤ J := by
      intro b; simp only [Finsupp.single_apply]; split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    rw [if_pos hle]
    have hI0 : J - Finsupp.single a r = Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a (J.update a q) := by
      refine Finsupp.ext fun (b : Fin j) => ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent, Finsupp.add_apply,
        Finsupp.update_apply]
      by_cases hb : a = b
      · subst hb; simp; rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.add_sub_one_mul_self_eq_mul hp]; omega
      · simp [hb, Ne.symm hb]
    rw [hI0, coeff_scaleExponent_comp_powSubst a hp, coeff_exponentResiduePart, ← hI0, tsub_add_cancel_of_le hle]
  · intro m hm hmr
    split_ifs with hle
    · apply coeff_comp_powSubst_eq_zero_of_not_dvd a hp
      have hma : m ≤ J a := by have := hle a; simpa using this
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      intro hd
      have hm' : m < p := Finset.mem_range.1 hm
      obtain ⟨k, hk⟩ := hd
      have e1 : J a = m + p * k := by omega
      have e2 : (m + p * k) % p = m := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hm'
      apply hmr
      show m = J a % p
      rw [e1, e2]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hr) h

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma norm_coeff_exponentResiduePart_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (exponentResiduePart (p := p) a m F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

lemma isBounded_exponentResiduePart {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (exponentResiduePart (p := p) a m F) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (norm_coeff_exponentResiduePart_le a hF m)

lemma supNorm_exponentResiduePart_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (exponentResiduePart (p := p) a m F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (norm_coeff_exponentResiduePart_le a hF m)

lemma norm_coeff_comp_powSubst_le (hp : 1 ≤ p) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G) (fun I => ?_)
  rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial]
  split_ifs
  · rw [mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I
  · rw [mul_zero, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G

lemma isIntegral_X_pow (m : Fin j) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ n) := by
  induction n with
  | zero => simpa using Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul ih (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m)

lemma isIntegralPerturbation_artinSchreierSubst_expandVar {π : P} (hπ : ‖π‖ ≤ 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation (π ^ (p - 1)) (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a m) := by
  have hc : ‖π ^ (p - 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
  have hXp : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p) := isIntegral_X_pow m p
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar
  split_ifs with h
  · refine ⟨?_, hXp, -X m, fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m I, by ring⟩
    rw [sub_eq_add_neg]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hXp (fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hc) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) I)
  · exact ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, 0, fun I => by simp, by simp⟩

lemma admissible_zero_artinSchreierSubst (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m =>
  ⟨(isIntegralPerturbation_artinSchreierSubst_expandVar a hπ m).1, by
    unfold Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst; split_ifs <;> simp [zero_pow (show p ≠ 0 by omega)]⟩

lemma admissible_zero_powSubst (hp : 1 ≤ p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar (P := P) p a) := fun m => by
  refine ⟨?_, ?_⟩
  · unfold Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar; split_ifs
    · exact isIntegral_X_pow m p
    · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m
  · unfold Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar; split_ifs
    · simp [zero_pow (show p ≠ 0 by omega)]
    · simp

variable [CompleteSpace P]

lemma norm_coeff_comp_artinSchreierSubst_sub_comp_powSubst_le (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a π) G) - coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G)‖ ≤ ‖π ^ (p - 1)‖ * Desingularization.NonarchimedeanAnalysis.supNorm G := by
  have hs1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst (admissible_zero_artinSchreierSubst (p := p) a hp hπ) le_rfl zero_lt_one hG J
  have hs2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst (admissible_zero_powSubst (P := P) (p := p) a hp) le_rfl zero_lt_one hG J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← hs1.tsum_sub hs2]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.monomialSubst (le_of_eq_of_le (norm_pow _ _) (pow_le_one₀ (norm_nonneg _) hπ))
    (isIntegralPerturbation_artinSchreierSubst_expandVar a hπ) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π ^ (p - 1)‖ * ‖coeff J R‖ ≤ ‖π ^ (p - 1)‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
