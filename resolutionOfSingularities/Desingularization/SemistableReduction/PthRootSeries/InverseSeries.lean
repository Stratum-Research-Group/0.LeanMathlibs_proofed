import Desingularization.SemistableReduction.PthRootSeries.OrderAtLeast
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PthRootSeries

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R] (i : σ) (u : MvPowerSeries σ R)

noncomputable def inverseIterate : ℕ → MvPowerSeries σ R
  | 0 => X i
  | n + 1 => X i - subst (replaceVariable i (inverseIterate n)) u

noncomputable def inverseSeries : MvPowerSeries σ R := fun J => coeff J (inverseIterate i u J.degree)

lemma coeff_inverseSeries (J : σ →₀ ℕ) : coeff J (inverseSeries i u) = coeff J (inverseIterate i u J.degree) := rfl

variable {i u}

lemma replaceVariable_X : replaceVariable i (X i : MvPowerSeries σ R) = X := by
  funext m; unfold replaceVariable; split_ifs with h <;> simp [h]

lemma constantCoeff_inverseIterate (hu0 : constantCoeff u = 0) : ∀ n, constantCoeff (inverseIterate i u n) = 0
  | 0 => by simp [inverseIterate]
  | n + 1 => by
    rw [inverseIterate, map_sub, constantCoeff_subst_eq_zero (hasSubst_replaceVariable (constantCoeff_inverseIterate hu0 n)) (constantCoeff_replaceVariable (constantCoeff_inverseIterate hu0 n)) hu0]
    simp

variable (hu0 : constantCoeff u = 0) (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
include hu0 hu

lemma hasOrderAtLeast_inverseIterate_succ_sub : ∀ n, HasOrderAtLeast (n + 1) (inverseIterate i u (n + 1) - inverseIterate i u n)
  | 0 => by
    simp only [inverseIterate]
    rw [replaceVariable_X, subst_self, id, sub_sub_cancel_left]
    exact (hasOrderAtLeast_one_iff.2 hu0).neg
  | n + 1 => by
    have h := hasOrderAtLeast_subst_replaceVariable_sub i u hu (constantCoeff_inverseIterate hu0 (n + 1)) (constantCoeff_inverseIterate hu0 n) (hasOrderAtLeast_inverseIterate_succ_sub n)
    have e : inverseIterate i u (n + 1 + 1) - inverseIterate i u (n + 1) =
        -(subst (replaceVariable i (inverseIterate i u (n + 1))) u - subst (replaceVariable i (inverseIterate i u n)) u) := by
      rw [inverseIterate, inverseIterate]; ring
    rw [e]; exact h.neg

lemma hasOrderAtLeast_inverseIterate_sub_of_le (L : ℕ) : ∀ n, L ≤ n → HasOrderAtLeast L (inverseIterate i u n - inverseIterate i u L)
  | 0 => fun h => by rw [Nat.le_zero.1 h, sub_self]; exact HasOrderAtLeast.zero _
  | n + 1 => fun h => by
    rcases Nat.lt_or_ge n L with h' | h'
    · rw [show n + 1 = L by omega, sub_self]; exact HasOrderAtLeast.zero _
    · have e : inverseIterate i u (n + 1) - inverseIterate i u L = (inverseIterate i u (n + 1) - inverseIterate i u n) + (inverseIterate i u n - inverseIterate i u L) := by
        ring
      rw [e]
      exact ((hasOrderAtLeast_inverseIterate_succ_sub hu0 hu n).mono (by omega)).add (hasOrderAtLeast_inverseIterate_sub_of_le L n h')

lemma hasOrderAtLeast_inverseSeries_sub_inverseIterate (n : ℕ) : HasOrderAtLeast (n + 1) (inverseSeries i u - inverseIterate i u n) := by
  intro I hI
  rw [map_sub, coeff_inverseSeries, sub_eq_zero]
  rcases Nat.lt_or_ge I.degree n with h | h
  · have h1 := hasOrderAtLeast_inverseIterate_sub_of_le hu0 hu (I.degree + 1) n (by omega) I (by omega)
    have h2 := hasOrderAtLeast_inverseIterate_succ_sub hu0 hu I.degree I (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · rw [show I.degree = n by omega]

lemma constantCoeff_inverseSeries : constantCoeff (inverseSeries i u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_inverseSeries]
  simp [inverseIterate]

lemma coeff_single_one_eq_zero : coeff (Finsupp.single i 1) u = 0 := by
  by_contra h
  have h2 := hu _ h (by simp)
  simp [Finsupp.degree_single] at h2

lemma coeff_single_one_inverseSeries : coeff (Finsupp.single i 1) (inverseSeries i u) = 1 := by
  rw [coeff_inverseSeries, Finsupp.degree_single]
  simp only [inverseIterate]
  rw [map_sub, replaceVariable_X, subst_self, id, coeff_single_one_eq_zero hu0 hu]
  simp

lemma subst_inverseSeries_X_add : subst (replaceVariable i (inverseSeries i u)) (X i + u) = X i := by
  have hs := hasSubst_replaceVariable (i := i) (constantCoeff_inverseSeries hu0 hu)
  have hx : subst (replaceVariable i (inverseSeries i u)) (X i : MvPowerSeries σ R) = inverseSeries i u := by
    rw [subst_X hs]; simp [replaceVariable]
  rw [subst_add hs, hx]
  apply eq_of_forall_hasOrderAtLeast_sub
  intro n
  apply HasOrderAtLeast.mono _ (Nat.le_succ n)
  have e : inverseSeries i u + subst (replaceVariable i (inverseSeries i u)) u - X i =
      (inverseSeries i u - inverseIterate i u n) + (subst (replaceVariable i (inverseSeries i u)) u - subst (replaceVariable i (inverseIterate i u n)) u) -
        (inverseIterate i u (n + 1) - inverseIterate i u n) := by
    rw [inverseIterate]; ring
  rw [e]
  exact ((hasOrderAtLeast_inverseSeries_sub_inverseIterate hu0 hu n).add ((hasOrderAtLeast_subst_replaceVariable_sub i u hu (constantCoeff_inverseSeries hu0 hu) (constantCoeff_inverseIterate hu0 n)
    (hasOrderAtLeast_inverseSeries_sub_inverseIterate hu0 hu n)).mono (by omega))).sub (hasOrderAtLeast_inverseIterate_succ_sub hu0 hu n)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {i : σ} {u : MvPowerSeries σ P}

lemma norm_sub_le_max_norm (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_coeff_X_le_one (m : σ) : ∀ I, ‖coeff I (X m : MvPowerSeries σ P)‖ ≤ 1 := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma norm_coeff_inverseIterate_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ n I, ‖coeff I (inverseIterate i u n)‖ ≤ 1
  | 0 => norm_coeff_X_le_one i
  | n + 1 => fun I => by
    rw [inverseIterate, map_sub]
    refine (norm_sub_le_max_norm _ _).trans (max_le (norm_coeff_X_le_one i I) ?_)
    refine norm_coeff_subst_le (constantCoeff_replaceVariable (constantCoeff_inverseIterate hu0 n)) (fun s => ?_) zero_le_one h1 I
    unfold replaceVariable; split_ifs
    · exact norm_coeff_inverseIterate_le_one hu0 h1 n
    · exact norm_coeff_X_le_one s

lemma norm_coeff_inverseSeries_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ I, ‖coeff I (inverseSeries i u)‖ ≤ 1 := fun I => norm_coeff_inverseIterate_le_one hu0 h1 I.degree I

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PthRootSeries
