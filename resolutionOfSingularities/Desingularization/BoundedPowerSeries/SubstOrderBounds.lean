import Desingularization.BoundedPowerSeries.PolydiscSeriesSupNorm
open MvPowerSeries

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_eq_single_of_degree_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ m, I = Finsupp.single m 1 := by
  have hne : I ≠ 0 := by rintro rfl; simp at h
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hne
  have hm1 : 1 ≤ I m := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hm)
  have hle : Finsupp.single m 1 ≤ I := by
    intro i; by_cases hi : i = m
    · subst hi; simpa using hm1
    · simp [Ne.symm hi]
  have hsplit : I = Finsupp.single m 1 + (I - Finsupp.single m 1) := (add_tsub_cancel_of_le hle).symm
  have hdeg : (I - Finsupp.single m 1).degree = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  refine ⟨m, ?_⟩
  rw [hsplit, (Finsupp.degree_eq_zero_iff _).1 hdeg, add_zero]

variable [DecidableEq (Fin j)]

lemma hasOrderAtLeast_mono {n m : ℕ} {g : PolydiscSeries j P} (h : HasOrderAtLeast n g) (hm : m ≤ n) : HasOrderAtLeast m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

lemma hasOrderAtLeast_zero (n : ℕ) : HasOrderAtLeast n (0 : PolydiscSeries j P) := fun J _ => by simp

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {f : PolydiscSeries j P} (h : constantCoeff f = 0) : HasOrderAtLeast 1 f := fun J hJ => by
  have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAtLeast_one_X (m : Fin j) : HasOrderAtLeast 1 (X m : PolydiscSeries j P) := hasOrderAtLeast_one_of_constantCoeff_eq_zero (constantCoeff_X m)

lemma hasOrderAtLeast_monomialSubst {κ : Fin j → PolydiscSeries j P} (hκ : ∀ m, HasOrderAtLeast 1 (κ m)) (I : Fin j →₀ ℕ) :
    HasOrderAtLeast I.degree (monomialSubst κ I) := by
  induction I using Finsupp.induction with
  | zero => simpa [monomialSubst_zero] using (hasOrderAtLeast_zero_one : HasOrderAtLeast 0 (1 : PolydiscSeries j P))
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_single, map_add, Finsupp.degree_single]
    have := ((hκ a).pow b).mul ih
    simpa using this

lemma hasOrderAtLeast_pow_sub_X_pow {κ : Fin j → PolydiscSeries j P} {d : ℕ} (hκ : ∀ m, HasOrderAtLeast 1 (κ m))
    (hE : ∀ m, HasOrderAtLeast d (κ m - X m)) (a : Fin j) (b : ℕ) :
    HasOrderAtLeast (b + d - 1) (κ a ^ b - X a ^ b) := by
  induction b with
  | zero => simp [hasOrderAtLeast_zero]
  | succ b ih =>
    have e : κ a ^ (b + 1) - X a ^ (b + 1) = (κ a ^ b - X a ^ b) * κ a + X a ^ b * (κ a - X a) := by ring
    rw [e]
    refine HasOrderAtLeast.add (hasOrderAtLeast_mono (ih.mul (hκ a)) (by omega)) ?_
    have := ((hasOrderAtLeast_one_X a).pow b).mul (hE a)
    exact hasOrderAtLeast_mono this (by omega)

lemma hasOrderAtLeast_monomialSubst_sub {κ : Fin j → PolydiscSeries j P} {d : ℕ} (hκ : ∀ m, HasOrderAtLeast 1 (κ m))
    (hE : ∀ m, HasOrderAtLeast d (κ m - X m)) (I : Fin j →₀ ℕ) :
    HasOrderAtLeast (I.degree + d - 1) (monomialSubst κ I - monomialSubst (fun m => X m) I) := by
  induction I using Finsupp.induction with
  | zero => simp [monomialSubst_zero, hasOrderAtLeast_zero]
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_add, monomialSubst_single, monomialSubst_single, map_add, Finsupp.degree_single]
    have e : κ a ^ b * monomialSubst κ f - X a ^ b * monomialSubst (fun m => X m) f =
        κ a ^ b * (monomialSubst κ f - monomialSubst (fun m => X m) f) + (κ a ^ b - X a ^ b) * monomialSubst (fun m => X m) f := by
      ring
    rw [e]
    refine HasOrderAtLeast.add ?_ ?_
    · exact hasOrderAtLeast_mono (((hκ a).pow b).mul ih) (by omega)
    · exact hasOrderAtLeast_mono ((hasOrderAtLeast_pow_sub_X_pow hκ hE a b).mul (hasOrderAtLeast_monomialSubst (fun m => hasOrderAtLeast_one_X m) f)) (by omega)

theorem eq_X_of_subst_eq_self {κ β : Fin j → PolydiscSeries j P} (hκ0 : ∀ m, constantCoeff (κ m) = 0)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    (hfix : ∀ l, subst κ (β l) = β l) : κ = fun m => X m := by
  have hS : HasSubst κ := hasSubst_of_constantCoeff_zero hκ0
  have hSX : HasSubst (fun m => (X m : PolydiscSeries j P)) := hasSubst_of_constantCoeff_zero fun m => constantCoeff_X m
  have hκ1 : ∀ m, HasOrderAtLeast 1 (κ m) := fun m => hasOrderAtLeast_one_of_constantCoeff_eq_zero (hκ0 m)
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (β a) with hL
  set R : Fin j → PolydiscSeries j P := fun l => β l - C (constantCoeff (β l)) - ∑ m, C (L l m) * X m with hR
  have hR2 : ∀ l, HasOrderAtLeast 2 (R l) := by
    intro l J hJ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hJ with h0 | h1
    · have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      subst this
      simp [hR, coeff_zero_eq_constantCoeff_apply]
    · obtain ⟨m', rfl⟩ := exists_eq_single_of_degree_eq_one h1
      simp only [hR, map_sub, map_sum, coeff_C_mul, coeff_X, coeff_C]
      rw [Finset.sum_eq_single m']
      · simp [hL]
      · intro m _ hm
        rw [if_neg (fun h => hm ((Finsupp.single_left_inj one_ne_zero).1 h).symm), mul_zero]
      · simp
  have hsubst : ∀ f : PolydiscSeries j P, subst κ f = MvPowerSeries.substAlgHom (R := P) hS f := fun f => by rw [coe_substAlgHom]
  have hkey : ∀ l, ∑ m, C (L l m) * (κ m - X m) + (subst κ (R l) - R l) = 0 := by
    intro l
    have hb : β l = C (constantCoeff (β l)) + ∑ m, C (L l m) * X m + R l := by simp only [hR]; ring
    have h := hfix l
    have hsR : subst κ (β l) = C (constantCoeff (β l)) + ∑ m, C (L l m) * κ m + subst κ (R l) := by
      conv_lhs => rw [hb]
      rw [hsubst, hsubst, map_add, map_add, map_sum]
      congr 2
      · exact (MvPowerSeries.substAlgHom (R := P) hS).commutes _
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, ← hsubst (X m), subst_X hS]
        congr 1
        exact (MvPowerSeries.substAlgHom (R := P) hS).commutes _
    rw [hsR] at h
    have e : ∑ m, C (L l m) * (κ m - X m) + (subst κ (R l) - R l) =
        (C (constantCoeff (β l)) + ∑ m, C (L l m) * κ m + subst κ (R l)) -
          (C (constantCoeff (β l)) + ∑ m, C (L l m) * X m + R l) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e, h, ← hb, sub_self]
  have hSR : ∀ d, (∀ m, HasOrderAtLeast d (κ m - X m)) → ∀ l, HasOrderAtLeast (d + 1) (subst κ (R l) - R l) := by
    intro d hE l J hJ
    have hRX : R l = subst (fun m => (X m : PolydiscSeries j P)) (R l) := by rw [subst_self]; rfl
    rw [map_sub]
    conv_lhs => arg 2; rw [hRX]
    rw [coeff_subst hS, coeff_subst hSX, ← finsum_sub_distrib (coeff_subst_finite hS _ _)
      (coeff_subst_finite hSX _ _)]
    refine finsum_eq_zero_of_forall_eq_zero fun I => ?_
    rw [← smul_sub]
    by_cases hI : I.degree < 2
    · rw [hR2 l I hI, zero_smul]
    · have := hasOrderAtLeast_monomialSubst_sub hκ1 hE I J (by omega)
      rw [map_sub] at this
      simp only [monomialSubst] at this
      rw [this, smul_zero]
  have ind : ∀ d, ∀ m, HasOrderAtLeast (d + 1) (κ m - X m) := by
    intro d
    induction d with
    | zero => intro m; exact hasOrderAtLeast_one_of_constantCoeff_eq_zero (by rw [map_sub, hκ0, constantCoeff_X, sub_zero])
    | succ d ih =>
      intro m J hJ
      by_cases hJd : J.degree < d + 1
      · exact ih m J hJd
      have hv : L.mulVec (fun m => coeff J (κ m - X m)) = 0 := by
        funext l
        have h := congrArg (coeff J) (hkey l)
        rw [map_add, hSR (d + 1) ih l J hJ, add_zero, map_sum, map_zero] at h
        simp only [coeff_C_mul] at h
        simpa [Matrix.mulVec, dotProduct] using h
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) m
  funext m
  ext J
  have := ind J.degree m J (by omega)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
