import Desingularization.CompleteValuedFields.CoeffPowExpand
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

noncomputable def exponentFinsupp (I : Fin j → Fin p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma exponentFinsupp_apply (I : Fin j → Fin p) (m : Fin j) : exponentFinsupp I m = I m := by
  simp [exponentFinsupp]

lemma exponentFinsupp_eq_sum (I : Fin j → Fin p) : exponentFinsupp I = ∑ m, Finsupp.single m (I m : ℕ) := by
  ext m
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m (fun b _ hb => by
    rw [Finsupp.single_apply, if_neg hb]) (by simp), Finsupp.single_eq_same, exponentFinsupp_apply]

noncomputable def monomialX (I : Fin j → Fin p) : Polydisc.PolydiscSeries j P := ∏ m, X m ^ (I m : ℕ)

lemma monomialX_eq (I : Fin j → Fin p) : (monomialX I : Polydisc.PolydiscSeries j P) = monomial (exponentFinsupp I) 1 := by
  rw [monomialX]
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, ← exponentFinsupp_eq_sum]

noncomputable def seriesPBasisSum (a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P) : Polydisc.PolydiscSeries j P := ∑ I, monomialX I * a I ^ p

lemma exponentFinsupp_sub_ne_smul_of_ne {I J : Fin j → Fin p} (h : I ≠ J) (L L' : Fin j →₀ ℕ)
    (hle : exponentFinsupp I ≤ exponentFinsupp J + p • L) : exponentFinsupp J + p • L - exponentFinsupp I ≠ p • L' := by
  intro heq
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  have h1 := congrArg (fun K : Fin j →₀ ℕ => K m) heq
  have h2 : exponentFinsupp I m ≤ exponentFinsupp J m + p * L m := by
    have := hle m; simpa using this
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [exponentFinsupp_apply, exponentFinsupp_apply] at h1 h2
  have h3 : (J m : ℕ) + p * L m = I m + p * L' m := by omega
  have h4 := congrArg (· % p) h3
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J m).isLt,
    Nat.mod_eq_of_lt (I m).isLt] at h4
  exact hm (Fin.ext h4.symm)

lemma coeff_seriesPBasisSum (a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P) (J : Fin j → Fin p) (L : Fin j →₀ ℕ) :
    coeff (exponentFinsupp J + p • L) (seriesPBasisSum a) = coeff L (a J) ^ p := by
  rw [seriesPBasisSum, map_sum, Finset.sum_eq_single J]
  · rw [monomialX_eq, coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left,
      coeff_pow_smul]
  · intro I _ hNe
    rw [monomialX_eq, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]; exact coeff_pow_of_not_dvd _ _ (exponentFinsupp_sub_ne_smul_of_ne hNe L · hle)
    · rfl
  · intro h; exact absurd (Finset.mem_univ J) h

lemma exists_eq_exponentFinsupp_add_smul (K : Fin j →₀ ℕ) : ∃ (J : Fin j → Fin p) (L : Fin j →₀ ℕ), K = exponentFinsupp J + p • L := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun m => ⟨K m % p, Nat.mod_lt _ hp⟩, Finsupp.equivFunOnFinite.symm fun m => K m / p, ?_⟩
  ext m
  simp [exponentFinsupp_apply, Nat.mod_add_div]

lemma hasBoundedCoeffs_seriesPBasisSum {a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P} (ha : ∀ I, HasBoundedCoeffs (a I)) : HasBoundedCoeffs (seriesPBasisSum a) :=
  hasBoundedCoeffs_sum _ _ fun I _ => hasBoundedCoeffs_mul (by rw [monomialX_eq]; exact ⟨1, fun K => by
    rw [coeff_monomial]; split_ifs <;> simp⟩) (hasBoundedCoeffs_pow (ha I) p)

theorem supNorm_pow_le_seriesPBasisSum {a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P} (ha : ∀ I, HasBoundedCoeffs (a I))
    (J : Fin j → Fin p) : supNorm (a J) ^ p ≤ supNorm (seriesPBasisSum a) := by
  rw [← supNorm_pow (ha J)]
  refine supNorm_le (supNorm_nonneg _) fun K => ?_
  by_cases hK : ∃ L, K = p • L
  · obtain ⟨L, rfl⟩ := hK
    rw [coeff_pow_smul, ← coeff_seriesPBasisSum a J L]
    exact norm_coeff_le_supNorm (hasBoundedCoeffs_seriesPBasisSum ha) _
  · push Not at hK
    rw [coeff_pow_of_not_dvd _ _ hK, norm_zero]; exact supNorm_nonneg _

theorem exists_eq_seriesPBasisSum [IsAlgClosed P] {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    ∃ a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P, (∀ I, HasBoundedCoeffs (a I)) ∧ f = seriesPBasisSum a := by
  have hp := (Fact.out : p.Prime)
  choose rt hrt using fun c : P => IsAlgClosed.exists_pow_nat_eq c hp.pos
  let a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P := fun I L => rt (coeff (exponentFinsupp I + p • L) f)
  have hbd : ∀ I, HasBoundedCoeffs (a I) := fun I => ⟨max 1 (supNorm f), fun L => by
    show ‖rt _‖ ≤ _
    by_contra hlt
    push Not at hlt
    have h1 : 1 < ‖rt (coeff (exponentFinsupp I + p • L) f)‖ := (le_max_left _ _).trans_lt hlt
    have h2 : ‖rt (coeff (exponentFinsupp I + p • L) f)‖ ≤ ‖rt (coeff (exponentFinsupp I + p • L) f)‖ ^ p :=
      le_self_pow₀ h1.le hp.ne_zero
    rw [← norm_pow, hrt] at h2
    exact absurd ((h2.trans (norm_coeff_le_supNorm hf _)).trans (le_max_right 1 _)) (not_le.2 hlt)⟩
  refine ⟨a, hbd, ?_⟩
  ext K
  obtain ⟨J, L, rfl⟩ := exists_eq_exponentFinsupp_add_smul (p := p) K
  rw [coeff_seriesPBasisSum]
  exact (hrt _).symm

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
