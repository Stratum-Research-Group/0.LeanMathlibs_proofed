import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma coeff_C_add_X_pow (i : Fin n) (s : P) (k : ℕ) (J : Fin n →₀ ℕ) :
    coeff J ((C s + X i) ^ k : Polydisc.PolydiscSeries n P) =
      if J = Finsupp.single i (J i) then (k.choose (J i) : P) * s ^ (k - J i) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ t ∈ Finset.range (k + 1),
      coeff J ((X i : Polydisc.PolydiscSeries n P) ^ t * C s ^ (k - t) * (k.choose t : Polydisc.PolydiscSeries n P))
      = if t = J i ∧ J = Finsupp.single i (J i) then (k.choose (J i) : P) * s ^ (k - J i) else 0 := by
    intro t _
    rw [← map_natCast (C (σ := Fin n) (R := P)), ← map_pow, coeff_mul_C, coeff_mul_C, coeff_X_pow]
    by_cases hk : J = Finsupp.single i t
    · have hJi : J i = t := by rw [hk]; simp
      rw [if_pos hk, if_pos ⟨hJi.symm, hJi ▸ hk⟩, hJi]; ring
    · rw [if_neg hk, if_neg (fun (h : t = J i ∧ J = Finsupp.single i (J i)) => hk (h.1 ▸ h.2))]; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hJ : J = Finsupp.single i (J i)
  · simp only [hJ.symm, and_true]
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (J i)]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · simp [hJ]

lemma monomialSubst_translateSubst_eq_prod (a : Fin n → P) (I : Fin n →₀ ℕ) :
    monomialSubst (translateSubst a) I = ∏ m, (C (a m) + X m : Polydisc.PolydiscSeries n P) ^ (I m) := by
  rw [monomialSubst, Finsupp.prod_fintype _ _ (fun m => pow_zero _)]; rfl

lemma coeff_monomialSubst_translateSubst (a : Fin n → P) (I J : Fin n →₀ ℕ) :
    coeff J (monomialSubst (translateSubst a) I) = ∏ m, ((I m).choose (J m) : P) * a m ^ (I m - J m) := by
  classical
  rw [monomialSubst_translateSubst_eq_prod, coeff_prod]
  set l0 : Fin n →₀ (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun m => Finsupp.single m (J m)
    with hl0
  have hl0m : ∀ m, l0 m = Finsupp.single m (J m) := fun m => by simp [hl0]
  rw [Finset.sum_eq_single l0]
  · refine Finset.prod_congr rfl fun m _ => ?_
    rw [coeff_C_add_X_pow, hl0m, if_pos (by simp)]
    simp
  · intro l hl hne
    by_contra hprod
    have hall := Finset.prod_ne_zero_iff.1 hprod
    have hs : ∀ m, l m = Finsupp.single m (l m m) := fun m => by
      have h := hall m (Finset.mem_univ _)
      rw [coeff_C_add_X_pow] at h
      by_contra h'
      exact h (if_neg h')
    rw [Finset.mem_finsuppAntidiag] at hl
    apply hne
    ext m m'
    rw [hl0m]
    have hsum := congrArg (fun f : Fin n →₀ ℕ => f m) hl.1
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hsum
    have hsum' : ∑ c, l c m = l m m := by
      rw [Finset.sum_eq_single m]
      · intro c _ hc; rw [hs c, Finsupp.single_apply, if_neg hc]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsum'] at hsum
    rw [hs m, hsum]
  · intro h; exfalso; apply h
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    simp only [hl0m]
    exact Finsupp.univ_sum_single J

end

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
