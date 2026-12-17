import Desingularization.LogResolution.ContractionFlows.CoeffEqZeroBelowTotalDegree
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R] (i : σ) (u : MvPowerSeries σ R)

noncomputable def substInverseIterate : ℕ → MvPowerSeries σ R
  | 0 => X i
  | n + 1 => X i - subst (updateVariable i (substInverseIterate n)) u

noncomputable def substInverseLimit : MvPowerSeries σ R := fun J => coeff J (substInverseIterate i u J.degree)

lemma coeff_substInverseLimit (J : σ →₀ ℕ) : coeff J (substInverseLimit i u) = coeff J (substInverseIterate i u J.degree) := rfl

variable {i u}

lemma updateVariable_X : updateVariable i (X i : MvPowerSeries σ R) = X := by
  funext m; unfold updateVariable; split_ifs with h <;> simp [h]

lemma constantCoeff_substInverseIterate (hu0 : constantCoeff u = 0) : ∀ n, constantCoeff (substInverseIterate i u n) = 0
  | 0 => by simp [substInverseIterate]
  | n + 1 => by
    rw [substInverseIterate, map_sub, constantCoeff_subst_eq_zero (hasSubst_updateVariable (constantCoeff_substInverseIterate hu0 n)) (constantCoeff_updateVariable (constantCoeff_substInverseIterate hu0 n)) hu0]
    simp

variable (hu0 : constantCoeff u = 0) (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
include hu0 hu

lemma coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub : ∀ n, CoeffEqZeroBelowTotalDegree (n + 1) (substInverseIterate i u (n + 1) - substInverseIterate i u n)
  | 0 => by
    simp only [substInverseIterate]
    rw [updateVariable_X, subst_self, id, sub_sub_cancel_left]
    exact (coeffEqZeroBelowTotalDegree_one_iff.2 hu0).neg
  | n + 1 => by
    have h := coeffEqZeroBelowTotalDegree_subst_updateVariable_sub i u hu (constantCoeff_substInverseIterate hu0 (n + 1)) (constantCoeff_substInverseIterate hu0 n) (coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub n)
    have e : substInverseIterate i u (n + 1 + 1) - substInverseIterate i u (n + 1) =
        -(subst (updateVariable i (substInverseIterate i u (n + 1))) u - subst (updateVariable i (substInverseIterate i u n)) u) := by
      rw [substInverseIterate, substInverseIterate]; ring
    rw [e]; exact h.neg

lemma coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le (L : ℕ) : ∀ n, L ≤ n → CoeffEqZeroBelowTotalDegree L (substInverseIterate i u n - substInverseIterate i u L)
  | 0 => fun h => by rw [Nat.le_zero.1 h, sub_self]; exact CoeffEqZeroBelowTotalDegree.zero _
  | n + 1 => fun h => by
    rcases Nat.lt_or_ge n L with h' | h'
    · rw [show n + 1 = L by omega, sub_self]; exact CoeffEqZeroBelowTotalDegree.zero _
    · have e : substInverseIterate i u (n + 1) - substInverseIterate i u L = (substInverseIterate i u (n + 1) - substInverseIterate i u n) + (substInverseIterate i u n - substInverseIterate i u L) := by
        ring
      rw [e]
      exact ((coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu n).mono (by omega)).add (coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le L n h')

lemma coeffEqZeroBelowTotalDegree_substInverseLimit_sub (n : ℕ) : CoeffEqZeroBelowTotalDegree (n + 1) (substInverseLimit i u - substInverseIterate i u n) := by
  intro I hI
  rw [map_sub, coeff_substInverseLimit, sub_eq_zero]
  rcases Nat.lt_or_ge I.degree n with h | h
  · have h1 := coeffEqZeroBelowTotalDegree_substInverseIterate_sub_of_le hu0 hu (I.degree + 1) n (by omega) I (by omega)
    have h2 := coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu I.degree I (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · rw [show I.degree = n by omega]

lemma constantCoeff_substInverseLimit : constantCoeff (substInverseLimit i u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_substInverseLimit]
  simp [substInverseIterate]

lemma coeff_single_one_eq_zero : coeff (Finsupp.single i 1) u = 0 := by
  by_contra h
  have h2 := hu _ h (by simp)
  simp [Finsupp.degree_single] at h2

lemma coeff_single_one_substInverseLimit : coeff (Finsupp.single i 1) (substInverseLimit i u) = 1 := by
  rw [coeff_substInverseLimit, Finsupp.degree_single]
  simp only [substInverseIterate]
  rw [map_sub, updateVariable_X, subst_self, id, coeff_single_one_eq_zero hu0 hu]
  simp

lemma subst_updateVariable_substInverseLimit : subst (updateVariable i (substInverseLimit i u)) (X i + u) = X i := by
  have hs := hasSubst_updateVariable (i := i) (constantCoeff_substInverseLimit hu0 hu)
  have hx : subst (updateVariable i (substInverseLimit i u)) (X i : MvPowerSeries σ R) = substInverseLimit i u := by
    rw [subst_X hs]; simp [updateVariable]
  rw [subst_add hs, hx]
  apply eq_of_forall_coeffEqZeroBelowTotalDegree_sub
  intro n
  apply CoeffEqZeroBelowTotalDegree.mono _ (Nat.le_succ n)
  have e : substInverseLimit i u + subst (updateVariable i (substInverseLimit i u)) u - X i =
      (substInverseLimit i u - substInverseIterate i u n) + (subst (updateVariable i (substInverseLimit i u)) u - subst (updateVariable i (substInverseIterate i u n)) u) -
        (substInverseIterate i u (n + 1) - substInverseIterate i u n) := by
    rw [substInverseIterate]; ring
  rw [e]
  exact ((coeffEqZeroBelowTotalDegree_substInverseLimit_sub hu0 hu n).add ((coeffEqZeroBelowTotalDegree_subst_updateVariable_sub i u hu (constantCoeff_substInverseLimit hu0 hu) (constantCoeff_substInverseIterate hu0 n)
    (coeffEqZeroBelowTotalDegree_substInverseLimit_sub hu0 hu n)).mono (by omega))).sub (coeffEqZeroBelowTotalDegree_substInverseIterate_succ_sub hu0 hu n)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {i : σ} {u : MvPowerSeries σ P}

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_coeff_X_le_one (m : σ) : ∀ I, ‖coeff I (X m : MvPowerSeries σ P)‖ ≤ 1 := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma norm_coeff_substInverseIterate_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ n I, ‖coeff I (substInverseIterate i u n)‖ ≤ 1
  | 0 => norm_coeff_X_le_one i
  | n + 1 => fun I => by
    rw [substInverseIterate, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le (norm_coeff_X_le_one i I) ?_)
    refine norm_coeff_subst_le (constantCoeff_updateVariable (constantCoeff_substInverseIterate hu0 n)) (fun s => ?_) zero_le_one h1 I
    unfold updateVariable; split_ifs
    · exact norm_coeff_substInverseIterate_le_one hu0 h1 n
    · exact norm_coeff_X_le_one s

lemma norm_coeff_substInverseLimit_le_one (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ I, ‖coeff I (substInverseLimit i u)‖ ≤ 1 := fun I => norm_coeff_substInverseIterate_le_one hu0 h1 I.degree I

end

end Desingularization.LogResolution.ArtinSchreierFlows.SubstitutionInverseLimit
