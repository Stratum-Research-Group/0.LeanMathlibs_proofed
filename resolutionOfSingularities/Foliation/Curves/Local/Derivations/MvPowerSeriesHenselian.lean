import Mathlib

namespace Foliation.Curves.Local.Derivations

open MvPowerSeries

theorem mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero {σ κ : Type*} [Finite σ] [CommRing κ]
    (φ : MvPowerSeries σ κ) (h0 : constantCoeff φ = 0) :
    φ ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) := by
  classical
  have := Fintype.ofFinite σ

  let sel : (m : σ →₀ ℕ) → m ≠ 0 → σ := fun m h => (Finsupp.ne_iff.mp h).choose
  have hsel : ∀ (m : σ →₀ ℕ) (h : m ≠ 0), m (sel m h) ≠ 0 := fun m h =>
    (Finsupp.ne_iff.mp h).choose_spec
  have hne : ∀ (n : σ →₀ ℕ) (i : σ), n + Finsupp.single i 1 ≠ 0 := by
    intro n i h
    have := congrArg (fun m => m i) h
    simp at this
  let ψ : σ → MvPowerSeries σ κ := fun i => fun n =>
    if sel (n + Finsupp.single i 1) (hne n i) = i then coeff (n + Finsupp.single i 1) φ else 0
  have key : φ = ∑ i, X i * ψ i := by
    ext m
    rw [map_sum]
    by_cases hm : m = 0
    · subst hm
      rw [show coeff (0 : σ →₀ ℕ) φ = constantCoeff φ from rfl, h0]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [X_def, coeff_monomial_mul]
      simp
    · rw [Finset.sum_eq_single (sel m hm)]
      · rw [X_def, coeff_monomial_mul]
        have hs : Finsupp.single (sel m hm) 1 ≤ m := by
          rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (hsel m hm)
        rw [if_pos hs, _root_.one_mul]
        show _ = (if sel (m - Finsupp.single (sel m hm) 1 + Finsupp.single (sel m hm) 1) (hne _ _) =
          sel m hm then coeff (m - Finsupp.single (sel m hm) 1 + Finsupp.single (sel m hm) 1) φ
          else 0)
        simp only [tsub_add_cancel_of_le hs, if_true]
      · intro i _ hi
        rw [X_def, coeff_monomial_mul]
        split_ifs with hs
        · rw [_root_.one_mul]
          show (if sel (m - Finsupp.single i 1 + Finsupp.single i 1) (hne _ _) = i then
            coeff (m - Finsupp.single i 1 + Finsupp.single i 1) φ else 0) = 0
          simp only [tsub_add_cancel_of_le hs]
          rw [if_neg (Ne.symm hi)]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem mvPowerSeries_maximalIdeal_eq_span_X {σ κ : Type*} [Finite σ] [Field κ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ κ) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ κ)) := by
  apply le_antisymm
  · intro φ hφ
    apply mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero
    by_contra h
    exact hφ (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change X i ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ κ)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp

theorem mvPowerSeries_henselian (σ κ : Type*) [Finite σ] [Field κ] :
    HenselianLocalRing (MvPowerSeries σ κ) where
  is_henselian := by
    intro f hf a₀ h₁ h₂
    have H : HenselianRing (MvPowerSeries σ κ) (Ideal.span (Set.range X)) := inferInstance
    rw [mvPowerSeries_maximalIdeal_eq_span_X] at h₁ ⊢
    exact H.is_henselian f hf a₀ h₁ (h₂.map _)

theorem powerSeries_henselian (κ : Type*) [Field κ] : HenselianLocalRing (PowerSeries κ) :=
  mvPowerSeries_henselian Unit κ

end Foliation.Curves.Local.Derivations
