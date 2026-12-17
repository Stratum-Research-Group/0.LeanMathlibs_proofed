import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuationRingClosure
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {j : ℕ} {P : Type u} [Field P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

noncomputable def toField (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma toField_apply (I : Fin j → Fin p) (m : Fin j) : toField I m = (I m : ℕ) := by simp [toField]

lemma prod_X_pow (e : Fin j → ℕ) :
    (∏ m, (X m : series j P) ^ e m) = MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have h : ∀ s : Finset (Fin j), ∏ m ∈ s, (X m : series j P) ^ e m =
      MvPowerSeries.monomial (∑ m ∈ s, Finsupp.single m (e m)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  have hs : (∑ m, Finsupp.single m (e m)) = Finsupp.equivFunOnFinite.symm e := by
    ext i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Finsupp.single_apply, hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h, hs]

lemma pow_char_eq (h : series j P) :
    h ^ p = map (frobenius P p) (expand p hp.out.ne_zero h) := by
  haveI : ExpChar P p := ExpChar.prime hp.out
  exact (map_frobenius_expand p hp.out.ne_zero).symm

lemma coeff_pow_char_smul (h : series j P) (K : Fin j →₀ ℕ) : coeff (p • K) (h ^ p) = coeff K h ^ p := by
  rw [pow_char_eq, coeff_map, coeff_expand_smul]; rfl

lemma coeff_pow_char_of_not_dvd (h : series j P) {K : Fin j →₀ ℕ} {i : Fin j} (hi : ¬ p ∣ K i) :
    coeff K (h ^ p) = 0 := by
  rw [pow_char_eq, coeff_map, coeff_expand_of_not_dvd _ _ _ hi, map_zero]

lemma coeff_pow_char (h : series j P) (K : Fin j →₀ ℕ) :
    coeff K (h ^ p) = 0 ∨ ∃ K', K = p • K' ∧ coeff K (h ^ p) = coeff K' h ^ p := by
  by_cases hK : ∀ i, p ∣ K i
  · right
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => K i / p, ?_, ?_⟩
    · ext i; simp [Nat.mul_div_cancel' (hK i)]
    · have e : K = p • Finsupp.equivFunOnFinite.symm fun i => K i / p := by
        ext i; simp [Nat.mul_div_cancel' (hK i)]
      conv_lhs => rw [e]
      rw [coeff_pow_char_smul]
  · push Not at hK
    obtain ⟨i, hi⟩ := hK
    exact Or.inl (coeff_pow_char_of_not_dvd h hi)

variable (root : ∀ a : P, ∃ b : P, b ^ p = a)
include root

theorem exists_frobenius_decomposition (g : series j P) : ∃ h : (Fin j → Fin p) → series j P,
    g = ∑ I, (∏ m, (X m : series j P) ^ (I m : ℕ)) * h I ^ p ∧
    ∀ I K, coeff K (h I ^ p) = 0 ∨ ∃ K', coeff K (h I ^ p) = coeff K' g := by
  classical
  choose r hr using root
  let h : (Fin j → Fin p) → series j P := fun I J => r (coeff (p • J + toField I) g)
  have hh : ∀ I J, coeff J (h I) ^ p = coeff (p • J + toField I) g := fun I J => hr _
  refine ⟨h, ?_, fun I K => ?_⟩
  · ext K
    rw [map_sum]
    simp_rw [prod_X_pow, coeff_monomial_mul, one_mul]
    have hp0 := hp.out.pos
    let I₀ : Fin j → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp0⟩
    let K' : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    have hle : toField I₀ ≤ K := fun m => by rw [toField_apply]; exact Nat.mod_le _ _
    have hsub : K - toField I₀ = p • K' := by
      have hK' : ∀ m, K' m = K m / p := fun m => by simp [K']
      ext m; simp only [Finsupp.coe_tsub, Pi.sub_apply, toField_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, hK', I₀]
      have := Nat.mod_add_div (K m) p; omega
    rw [Finset.sum_eq_single I₀]
    · show coeff K g = (if toField I₀ ≤ K then coeff (K - toField I₀) (h I₀ ^ p) else 0)
      rw [if_pos hle, hsub, coeff_pow_char_smul, hh]
      congr 1
      rw [← hsub, tsub_add_cancel_of_le hle]
    · intro I _ hI
      show (if toField I ≤ K then coeff (K - toField I) (h I ^ p) else 0) = 0
      split_ifs with hIK
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
          by_contra hc; push Not at hc; exact hI (funext hc)
        apply coeff_pow_char_of_not_dvd (i := m)
        intro hd
        apply hm
        have h1 : (toField I) m ≤ K m := hIK m
        rw [toField_apply] at h1
        have h2 : p ∣ K m - (I m : ℕ) := by
          simpa [toField_apply] using hd
        ext
        simp only [I₀]
        have h3 := (I m).2
        obtain ⟨c, hc⟩ := h2
        have : K m = (I m : ℕ) + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rcases coeff_pow_char (h I) K with h0 | ⟨K', _, hK'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨_, hK'.trans (hh I K')⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma hasBoundedCoeffs_of_pow_char {h : series j P} {S : ℝ} (hS : 0 ≤ S) (hb : ∀ K, ‖coeff K (h ^ p)‖ ≤ S) :
    IsBounded h ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm h ^ p ≤ S := by
  have hb1 : IsBounded h := by
    refine ⟨max 1 S, fun J => ?_⟩
    have e := hb (p • J)
    rw [coeff_pow_char_smul, norm_pow] at e
    by_cases h1 : ‖coeff J h‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      have : ‖coeff J h‖ ≤ ‖coeff J h‖ ^ p := by
        calc ‖coeff J h‖ = ‖coeff J h‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖coeff J h‖ ^ p := pow_le_pow_right₀ h1.le hp.out.one_lt.le
      exact (this.trans e).trans (le_max_right _ _)
  refine ⟨hb1, ?_⟩
  rw [← SeriesComposition.supNorm_pow hb1]
  exact SeriesComposition.supNorm_le hS hb

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
