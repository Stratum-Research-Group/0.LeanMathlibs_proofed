import Mathlib
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

variable {R : Type*} [CommRing R] {j : ℕ}

noncomputable def henselPoint (m : Fin j) (g : MvPowerSeries (Fin j) R) : MvPowerSeries (Fin j) R :=
  fun J => if (∀ l : Fin j, l < m → J l = 0) then coeff (J + Finsupp.single m 1) g else 0

lemma coeff_pow_eq (m : Fin j) (g : MvPowerSeries (Fin j) R) (J : Fin j →₀ ℕ) :
    coeff J (henselPoint m g) = if (∀ l : Fin j, l < m → J l = 0) then coeff (J + Finsupp.single m 1) g else 0 :=
  rfl

theorem exists_decomposition (g : MvPowerSeries (Fin j) R) : g = C (constantCoeff g) + ∑ m, X m * henselPoint m g := by
  classical
  ext K
  rw [map_add, map_sum, coeff_C]
  simp_rw [X_def, coeff_monomial_mul, one_mul, coeff_pow_eq]
  by_cases hK : K = 0
  · subst hK
    have hs : ∀ m : Fin j, ¬ (Finsupp.single m 1 ≤ (0 : Fin j →₀ ℕ)) := fun m h => by
      have := Finsupp.single_le_iff.1 h; simp at this
    simp only [hs, if_false, Finset.sum_const_zero, add_zero,
      coeff_zero_eq_constantCoeff_apply, if_true]
  · rw [if_neg hK, zero_add]
    have hne : K.support.Nonempty := Finsupp.support_nonempty_iff.2 hK
    set m0 := K.support.min' hne with hm0
    have hm0mem : m0 ∈ K.support := Finset.min'_mem _ _
    have hKm0 : K m0 ≠ 0 := Finsupp.mem_support_iff.1 hm0mem
    have hbelow : ∀ l, l < m0 → K l = 0 := by
      intro l hl; by_contra hc
      exact absurd (Finset.min'_le K.support l (Finsupp.mem_support_iff.2 hc)) (not_le.2 hl)
    rw [Finset.sum_eq_single m0]
    · have hle : Finsupp.single m0 1 ≤ K := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hKm0)
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro l hl
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hl), hbelow l hl, Nat.sub_zero]
    · intro m _ hm
      split_ifs with h1 h2
      · exfalso
        have hKm : K m ≠ 0 := by
          have := Finsupp.single_le_iff.1 h1; omega
        have hlt : m0 < m := lt_of_le_of_ne (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hKm))
          (Ne.symm hm)
        have := h2 m0 hlt
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hlt), Nat.sub_zero] at this
        exact hKm0 this
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

theorem filtration_of_algebraic {S Q : Type*} [CommRing S] [CommRing Q] [Algebra S Q]
    (φ ψ : MvPowerSeries (Fin j) S →ₐ[S] Q) (F : ℕ → Ideal Q)
    (h1 : ∀ M x y, x ∈ F 1 → y ∈ F M → x * y ∈ F (M + 1)) (h0 : ∀ x, x ∈ F 0)
    (hsep : ∀ x, (∀ M, x ∈ F M) → x = 0)
    (hX : ∀ m, φ (X m) = ψ (X m)) (hX1 : ∀ m, φ (X m) ∈ F 1) : φ = ψ := by
  have hC : ∀ a : S, φ (C a) = ψ (C a) := by
    intro a
    have : (C a : MvPowerSeries (Fin j) S) = algebraMap S _ a := rfl
    rw [this, φ.commutes, ψ.commutes]
  have key : ∀ M g, φ g - ψ g ∈ F M := by
    intro M
    induction M with
    | zero => intro g; exact h0 _
    | succ M ih =>
      intro g
      have e : φ g - ψ g = ∑ m, φ (X m) * (φ (henselPoint m g) - ψ (henselPoint m g)) := by
        conv_lhs => rw [exists_decomposition g]
        simp only [map_add, map_sum, map_mul, hC, hX]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [e]
      exact Ideal.sum_mem _ fun m _ => h1 M _ _ (hX1 m) (ih _)
  exact AlgHom.ext fun g => sub_eq_zero.1 (hsep _ fun M => key M g)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
