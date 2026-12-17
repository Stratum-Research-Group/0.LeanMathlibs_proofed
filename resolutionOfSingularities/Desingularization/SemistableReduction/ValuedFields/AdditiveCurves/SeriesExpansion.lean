import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PowerCoefficientsNotDvd
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

noncomputable def exponent (I : Fin j → Fin p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma expansion_apply (I : Fin j → Fin p) (m : Fin j) : exponent I m = I m := by
  simp [exponent]

lemma expansion_eq_sum (I : Fin j → Fin p) : exponent I = ∑ m, Finsupp.single m (I m : ℕ) := by
  ext m
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m (fun b _ hb => by
    rw [Finsupp.single_apply, if_neg hb]) (by simp), Finsupp.single_eq_same, expansion_apply]

noncomputable def mulX (I : Fin j → Fin p) : GlobalFrames.series j P := ∏ m, X m ^ (I m : ℕ)

lemma maximalIdeal_eq (I : Fin j → Fin p) : (mulX I : GlobalFrames.series j P) = MvPowerSeries.monomial (exponent I) 1 := by
  rw [mulX]
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, ← expansion_eq_sum]

noncomputable def functionFamily (a : (Fin j → Fin p) → GlobalFrames.series j P) : GlobalFrames.series j P := ∑ I, mulX I * a I ^ p

lemma expansion_ne_of_ne {I J : Fin j → Fin p} (h : I ≠ J) (L L' : Fin j →₀ ℕ)
    (hle : exponent I ≤ exponent J + p • L) : exponent J + p • L - exponent I ≠ p • L' := by
  intro heq
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  have h1 := congrArg (fun K : Fin j →₀ ℕ => K m) heq
  have h2 : exponent I m ≤ exponent J m + p * L m := by
    have := hle m; simpa using this
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [expansion_apply, expansion_apply] at h1 h2
  have h3 : (J m : ℕ) + p * L m = I m + p * L' m := by omega
  have h4 := congrArg (· % p) h3
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J m).isLt,
    Nat.mod_eq_of_lt (I m).isLt] at h4
  exact hm (Fin.ext h4.symm)

lemma coeff_series (a : (Fin j → Fin p) → GlobalFrames.series j P) (J : Fin j → Fin p) (L : Fin j →₀ ℕ) :
    coeff (exponent J + p • L) (functionFamily a) = coeff L (a J) ^ p := by
  rw [functionFamily, map_sum, Finset.sum_eq_single J]
  · rw [maximalIdeal_eq, coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left,
      coeff_pow_smul]
  · intro I _ hIndexNe
    rw [maximalIdeal_eq, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]; exact coeff_pow_of_not_dvd _ _ (expansion_ne_of_ne hIndexNe L · hle)
    · rfl
  · intro h; exact absurd (Finset.mem_univ J) h

lemma decomposition (K : Fin j →₀ ℕ) : ∃ (J : Fin j → Fin p) (L : Fin j →₀ ℕ), K = exponent J + p • L := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun m => ⟨K m % p, Nat.mod_lt _ hp⟩, Finsupp.equivFunOnFinite.symm fun m => K m / p, ?_⟩
  ext m
  simp [expansion_apply, Nat.mod_add_div]

lemma hasBoundedCoeffs_series {a : (Fin j → Fin p) → GlobalFrames.series j P} (ha : ∀ I, IsBounded (a I)) : IsBounded (functionFamily a) :=
  hasBoundedCoeffs_sum _ _ fun I _ => hasBoundedCoeffs_mul (by rw [maximalIdeal_eq]; exact ⟨1, fun K => by
    rw [coeff_monomial]; split_ifs <;> simp⟩) (hasBoundedCoeffs_pow (ha I) p)

theorem sup_pow_le_series {a : (Fin j → Fin p) → GlobalFrames.series j P} (ha : ∀ I, IsBounded (a I))
    (J : Fin j → Fin p) : supNorm (a J) ^ p ≤ supNorm (functionFamily a) := by
  rw [← supNorm_pow (ha J)]
  refine supNorm_le (supNorm_nonneg _) fun K => ?_
  by_cases hK : ∃ L, K = p • L
  · obtain ⟨L, rfl⟩ := hK
    rw [coeff_pow_smul, ← coeff_series a J L]
    exact norm_coeff_le_supNorm (hasBoundedCoeffs_series ha) _
  · push Not at hK
    rw [coeff_pow_of_not_dvd _ _ hK, norm_zero]; exact supNorm_nonneg _

theorem exists_series [IsAlgClosed P] {f : GlobalFrames.series j P} (hf : IsBounded f) :
    ∃ a : (Fin j → Fin p) → GlobalFrames.series j P, (∀ I, IsBounded (a I)) ∧ f = functionFamily a := by
  have hp := (Fact.out : p.Prime)
  choose rt hrt using fun c : P => IsAlgClosed.exists_pow_nat_eq c hp.pos
  let a : (Fin j → Fin p) → GlobalFrames.series j P := fun I L => rt (coeff (exponent I + p • L) f)
  have hbd : ∀ I, IsBounded (a I) := fun I => ⟨max 1 (supNorm f), fun L => by
    show ‖rt _‖ ≤ _
    by_contra hlt
    push Not at hlt
    have h1 : 1 < ‖rt (coeff (exponent I + p • L) f)‖ := (le_max_left _ _).trans_lt hlt
    have h2 : ‖rt (coeff (exponent I + p • L) f)‖ ≤ ‖rt (coeff (exponent I + p • L) f)‖ ^ p :=
      le_self_pow₀ h1.le hp.ne_zero
    rw [← norm_pow, hrt] at h2
    exact absurd ((h2.trans (norm_coeff_le_supNorm hf _)).trans (le_max_right 1 _)) (not_le.2 hlt)⟩
  refine ⟨a, hbd, ?_⟩
  ext K
  obtain ⟨J, L, rfl⟩ := decomposition (p := p) K
  rw [coeff_series]
  exact (hrt _).symm

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
