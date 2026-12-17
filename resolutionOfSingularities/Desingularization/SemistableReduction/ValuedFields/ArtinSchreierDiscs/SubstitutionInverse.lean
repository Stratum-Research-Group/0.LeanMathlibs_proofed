import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ContractingSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R] (i : σ) (u : MvPowerSeries σ R)

noncomputable def iterate : ℕ → MvPowerSeries σ R
  | 0 => X i
  | n + 1 => X i - subst (update i (iterate n)) u

noncomputable def inverse : MvPowerSeries σ R := fun J => coeff J (iterate i u J.degree)

lemma coeff_inv (J : σ →₀ ℕ) : coeff J (inverse i u) = coeff J (iterate i u J.degree) := rfl

variable {i u}

lemma update_X : update i (X i : MvPowerSeries σ R) = X := by
  funext m; unfold update; split_ifs with h <;> simp [h]

lemma iterate_C (hu0 : constantCoeff u = 0) : ∀ n, constantCoeff (iterate i u n) = 0
  | 0 => by simp [iterate]
  | n + 1 => by
    rw [iterate, map_sub, constantCoeff_subst_eq_zero (hasseSchmidt_update (iterate_C hu0 n)) (update_C (iterate_C hu0 n)) hu0]
    simp

variable (hu0 : constantCoeff u = 0) (hu : ∀ d : σ →₀ ℕ, coeff d u ≠ 0 → 1 ≤ d i → 2 ≤ d.degree)
include hu0 hu

lemma iterate_succ : ∀ n, integerRing (n + 1) (iterate i u (n + 1) - iterate i u n)
  | 0 => by
    simp only [iterate]
    rw [update_X, subst_self, id, sub_sub_cancel_left]
    exact (gaussNorm_eq_one_iff.2 hu0).neg
  | n + 1 => by
    have h := contracting i u hu (iterate_C hu0 (n + 1)) (iterate_C hu0 n) (iterate_succ n)
    have e : iterate i u (n + 1 + 1) - iterate i u (n + 1) =
        -(subst (update i (iterate i u (n + 1))) u - subst (update i (iterate i u n)) u) := by
      rw [iterate, iterate]; ring
    rw [e]; exact h.neg

lemma iterate_stabilizes (L : ℕ) : ∀ n, L ≤ n → integerRing L (iterate i u n - iterate i u L)
  | 0 => fun h => by rw [Nat.le_zero.1 h, sub_self]; exact integerRing.zero_fun _
  | n + 1 => fun h => by
    rcases Nat.lt_or_ge n L with h' | h'
    · rw [show n + 1 = L by omega, sub_self]; exact integerRing.zero_fun _
    · have e : iterate i u (n + 1) - iterate i u L = (iterate i u (n + 1) - iterate i u n) + (iterate i u n - iterate i u L) := by
        ring
      rw [e]
      exact ((iterate_succ hu0 hu n).mono (by omega)).add (iterate_stabilizes L n h')

lemma gaussNorm_inv_le_one (n : ℕ) : integerRing (n + 1) (inverse i u - iterate i u n) := by
  intro I hI
  rw [map_sub, coeff_inv, sub_eq_zero]
  rcases Nat.lt_or_ge I.degree n with h | h
  · have h1 := iterate_stabilizes hu0 hu (I.degree + 1) n (by omega) I (by omega)
    have h2 := iterate_succ hu0 hu I.degree I (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · rw [show I.degree = n by omega]

lemma inv_C : constantCoeff (inverse i u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_inv]
  simp [iterate]

lemma coeff_unit_single : coeff (Finsupp.single i 1) u = 0 := by
  by_contra h
  have h2 := hu _ h (by simp)
  simp [Finsupp.degree_single] at h2

lemma inv_of_linear : coeff (Finsupp.single i 1) (inverse i u) = 1 := by
  rw [coeff_inv, Finsupp.degree_single]
  simp only [iterate]
  rw [map_sub, update_X, subst_self, id, coeff_unit_single hu0 hu]
  simp

lemma subst_inv : subst (update i (inverse i u)) (X i + u) = X i := by
  have hs := hasseSchmidt_update (i := i) (inv_C hu0 hu)
  have hx : subst (update i (inverse i u)) (X i : MvPowerSeries σ R) = inverse i u := by
    rw [subst_X hs]; simp [update]
  rw [subst_add hs, hx]
  apply eq_of_bigO
  intro n
  apply integerRing.mono _ (Nat.le_succ n)
  have e : inverse i u + subst (update i (inverse i u)) u - X i =
      (inverse i u - iterate i u n) + (subst (update i (inverse i u)) u - subst (update i (iterate i u n)) u) -
        (iterate i u (n + 1) - iterate i u n) := by
    rw [iterate]; ring
  rw [e]
  exact ((gaussNorm_inv_le_one hu0 hu n).add ((contracting i u hu (inv_C hu0 hu) (iterate_C hu0 n)
    (gaussNorm_inv_le_one hu0 hu n)).mono (by omega))).sub (iterate_succ hu0 hu n)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  {i : σ} {u : MvPowerSeries σ P}

lemma norm_sub_le_max_norm (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

lemma isIntegral_X (m : σ) : ∀ I, ‖coeff I (X m : MvPowerSeries σ P)‖ ≤ 1 := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_iterate (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ n I, ‖coeff I (iterate i u n)‖ ≤ 1
  | 0 => isIntegral_X i
  | n + 1 => fun I => by
    rw [iterate, map_sub]
    refine (norm_sub_le_max_norm _ _).trans (max_le (isIntegral_X i I) ?_)
    refine norm_coeff_subst_le (update_C (iterate_C hu0 n)) (fun s => ?_) zero_le_one h1 I
    unfold update; split_ifs
    · exact isIntegral_iterate hu0 h1 n
    · exact isIntegral_X s

lemma isIntegral_inv (hu0 : constantCoeff u = 0) (h1 : ∀ I, ‖coeff I u‖ ≤ 1) :
    ∀ I, ‖coeff I (inverse i u)‖ ≤ 1 := fun I => isIntegral_iterate hu0 h1 I.degree I

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ThickeningInverse
