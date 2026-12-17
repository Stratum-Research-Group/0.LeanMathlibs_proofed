import Desingularization.WeakFactorization.ToricBasisUpdate.KindedBasis.KindedBasis
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def originalKind {X : ToricChart k K} {T0 : ToricBasis X} : BasisIndex T0 → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem weight_sub (X : ToricChart k K) (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight.eq_1, map_sub]

theorem weight_sum_smul {ι : Type*} (X : ToricChart k K) (s : Finset ι) (c : ι → ℤ) (v : ι → Fin X.dim → ℤ) :
    X.weight (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * X.weight (v i) := by
  simp only [ToricChart.weight.eq_1, map_sum, map_zsmul, smul_eq_mul]

section
variable {X : ToricChart k K} (T0 : ToricBasis X) (Tc : Finset (BasisIndex T0)) (t0 : BasisIndex T0)

open Classical in
noncomputable def updatedVector (t : BasisIndex T0) : Fin X.dim → ℤ := if t ∈ Tc ∧ t ≠ t0 then T0.exponentVectors t - T0.exponentVectors t0 else T0.exponentVectors t

open Classical in
noncomputable def updatedCoefficient (t : BasisIndex T0) : (Fin X.dim → ℤ) →ₗ[ℤ] ℤ := if t = t0 then ∑ s ∈ Tc, T0.coefficients s else T0.coefficients t

open Classical in
noncomputable def updatedKind (U : BasisIndex T0 → Prop) (t : BasisIndex T0) : Fin 3 :=
  if t = t0 then 0 else if t ∈ Tc ∧ U t then 2 else originalKind t

theorem updatedVector_pivot : updatedVector T0 Tc t0 t0 = T0.exponentVectors t0 := by
  unfold updatedVector
  rw [if_neg (fun h => h.2 rfl)]

theorem updatedVector_of_mem {t : BasisIndex T0} (ht : t ∈ Tc) (h0 : t ≠ t0) : updatedVector T0 Tc t0 t = T0.exponentVectors t - T0.exponentVectors t0 := by
  unfold updatedVector
  rw [if_pos ⟨ht, h0⟩]

theorem updatedVector_of_not_mem {t : BasisIndex T0} (ht : t ∉ Tc) : updatedVector T0 Tc t0 t = T0.exponentVectors t := by
  unfold updatedVector
  rw [if_neg (fun h => ht h.1)]

theorem updatedCoefficient_pivot : updatedCoefficient T0 Tc t0 t0 = ∑ s ∈ Tc, T0.coefficients s := by
  unfold updatedCoefficient
  rw [if_pos rfl]

theorem updatedCoefficient_of_ne {t : BasisIndex T0} (h : t ≠ t0) : updatedCoefficient T0 Tc t0 t = T0.coefficients t := by
  unfold updatedCoefficient
  rw [if_neg h]

theorem updatedCoefficient_pivot_apply (m : Fin X.dim → ℤ) : updatedCoefficient T0 Tc t0 t0 m = ∑ s ∈ Tc, T0.coefficients s m := by
  rw [updatedCoefficient_pivot, LinearMap.sum_apply]

theorem updatedCoefficient_updatedVector (ht0 : t0 ∈ Tc) (t t' : BasisIndex T0) :
    updatedCoefficient T0 Tc t0 t (updatedVector T0 Tc t0 t') = if t = t' then 1 else 0 := by
  by_cases h : t = t0
  · rw [h, updatedCoefficient_pivot_apply]
    by_cases h' : t' = t0
    · rw [h', updatedVector_pivot]
      simp only [T0.dual, Finset.sum_ite_eq', if_pos ht0, ↓reduceIte]
    · have h'' : t0 ≠ t' := fun e => h' e.symm
      rw [if_neg h'']
      by_cases hm : t' ∈ Tc
      · rw [updatedVector_of_mem T0 Tc t0 hm h']
        simp only [map_sub, Finset.sum_sub_distrib, T0.dual, Finset.sum_ite_eq', if_pos hm, if_pos ht0, sub_self]
      · rw [updatedVector_of_not_mem T0 Tc t0 hm]
        simp only [T0.dual, Finset.sum_ite_eq', if_neg hm]
  · rw [updatedCoefficient_of_ne T0 Tc t0 h]
    by_cases hm : t' ∈ Tc ∧ t' ≠ t0
    · rw [updatedVector_of_mem T0 Tc t0 hm.1 hm.2, map_sub, T0.dual, T0.dual, if_neg h, sub_zero]
    · have hv : updatedVector T0 Tc t0 t' = T0.exponentVectors t' := by
        unfold updatedVector
        rw [if_neg hm]
      rw [hv, T0.dual]

theorem eq_zero_of_updatedCoefficient_eq_zero (ht0 : t0 ∈ Tc) (y : Fin X.dim → ℤ) (hy : X.weight y = 0) (h : ∀ t, updatedCoefficient T0 Tc t0 t y = 0) : y = 0 := by
  have h1 : ∀ t, t ≠ t0 → T0.coefficients t y = 0 := fun t ht => by
    have := h t
    rwa [updatedCoefficient_of_ne T0 Tc t0 ht] at this
  have h2 : T0.coefficients t0 y = 0 := by
    have := h t0
    rwa [updatedCoefficient_pivot_apply,
      Finset.sum_eq_single_of_mem t0 ht0 (fun s _ hs => h1 s hs)] at this
  rw [T0.9 y hy]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  by_cases ht : t = t0
  · rw [ht, h2, zero_smul]
  · rw [h1 t ht, zero_smul]

theorem eq_sum_updatedCoefficient_smul (ht0 : t0 ∈ Tc) (m : Fin X.dim → ℤ) (hm : X.weight m = 0) :
    m = ∑ t, updatedCoefficient T0 Tc t0 t m • updatedVector T0 Tc t0 t := by
  have hv : ∀ t, X.weight (updatedVector T0 Tc t0 t) = 0 := by
    intro t
    by_cases hm : t ∈ Tc ∧ t ≠ t0
    · rw [updatedVector_of_mem T0 Tc t0 hm.1 hm.2, weight_sub, T0.mem_maximal, T0.mem_maximal, sub_self]
    · have e : updatedVector T0 Tc t0 t = T0.exponentVectors t := by
        unfold updatedVector
        rw [if_neg hm]
      rw [e]
      exact T0.mem_maximal t
  refine (sub_eq_zero.mp (eq_zero_of_updatedCoefficient_eq_zero T0 Tc t0 ht0 _ ?_ ?_)).symm
  · rw [weight_sub, weight_sum_smul, hm]
    simp only [hv, mul_zero, Finset.sum_const_zero, sub_zero]
  · intro t
    rw [map_sub, map_sum]
    simp only [map_zsmul, updatedCoefficient_updatedVector T0 Tc t0 ht0, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]

theorem exists_unit_index_of_updatedKind_eq_one (U : BasisIndex T0 → Prop) (t : BasisIndex T0) (h : updatedKind T0 Tc t0 U t = 1) : ∃ j, t = .inr (.inl j) := by
  unfold updatedKind at h
  split_ifs at h with h0 h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases t with i | j | l
    · exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
    · exact ⟨j, rfl⟩
    · exact absurd (show (2 : Fin 3) = 1 from h) (by decide)

noncomputable def updatedBasis (U : BasisIndex T0 → Prop) (ht0 : t0 ∈ Tc) : KindedBasis T0 where
  vector := updatedVector T0 Tc t0
  coefficient := updatedCoefficient T0 Tc t0
  kind := updatedKind T0 Tc t0 U
  weight_vector_eq_zero := fun t => by
    unfold updatedVector; split_ifs
    · rw [weight_sub, T0.mem_maximal, T0.mem_maximal, sub_zero]
    · exact T0.mem_maximal t
  dual := updatedCoefficient_updatedVector T0 Tc t0 ht0
  eq_sum_coefficient_smul := eq_sum_updatedCoefficient_smul T0 Tc t0 ht0
  exists_unit_index_of_kind_eq_one := exists_unit_index_of_updatedKind_eq_one T0 Tc t0 U

theorem updatedKind_eq_two {U : BasisIndex T0 → Prop} {t : BasisIndex T0} (h : t ≠ t0) (h1 : t ∈ Tc ∧ U t) :
    updatedKind T0 Tc t0 U t = 2 := by
  unfold updatedKind
  rw [if_neg h, if_pos h1]

theorem updatedKind_of_ne {U : BasisIndex T0 → Prop} {t : BasisIndex T0} (h : t ≠ t0) (h1 : ¬ (t ∈ Tc ∧ U t)) :
    updatedKind T0 Tc t0 U t = originalKind t := by
  unfold updatedKind
  rw [if_neg h, if_neg h1]

theorem updatedKind_pivot {U : BasisIndex T0 → Prop} : updatedKind T0 Tc t0 U t0 = 0 := by
  unfold updatedKind
  rw [if_pos rfl]

theorem updatedKind_cases {U : BasisIndex T0 → Prop} {t : BasisIndex T0} {e : Fin 3} (he : e ≠ 2) (h : updatedKind T0 Tc t0 U t = e) :
    t = t0 ∨ (t ≠ t0 ∧ ¬ (t ∈ Tc ∧ U t) ∧ originalKind t = e) := by
  by_cases h0 : t = t0
  · exact Or.inl h0
  · right
    by_cases h1 : t ∈ Tc ∧ U t
    · rw [updatedKind_eq_two T0 Tc t0 h0 h1] at h
      exact absurd h.symm he
    · refine ⟨h0, h1, ?_⟩
      rwa [updatedKind_of_ne T0 Tc t0 h0 h1] at h

theorem originalKind_ne_two_of_updatedKind {U : BasisIndex T0 → Prop} {t : BasisIndex T0} (h0 : t ≠ t0) (h : updatedKind T0 Tc t0 U t ≠ 2) : originalKind t ≠ 2 := by
  by_cases h1 : t ∈ Tc ∧ U t
  · exact absurd (updatedKind_eq_two T0 Tc t0 h0 h1) h
  · rwa [updatedKind_of_ne T0 Tc t0 h0 h1] at h

theorem updatedCoefficient_nonneg {U : BasisIndex T0 → Prop} (hTc : ∀ s ∈ Tc, originalKind s ≠ 2) (m : Fin X.dim → ℤ)
    (hm : ∀ s, originalKind s ≠ 2 → 0 ≤ T0.coefficients s m) (t : BasisIndex T0) (ht : updatedKind T0 Tc t0 U t ≠ 2) : 0 ≤ updatedCoefficient T0 Tc t0 t m := by
  by_cases h0 : t = t0
  · rw [h0, updatedCoefficient_pivot_apply]
    exact Finset.sum_nonneg (fun s hs => hm s (hTc s hs))
  · rw [updatedCoefficient_of_ne T0 Tc t0 h0]
    exact hm t (originalKind_ne_two_of_updatedKind T0 Tc t0 h0 ht)

theorem updatedCoefficient_eq_zero {U : BasisIndex T0 → Prop} (hTc : ∀ s ∈ Tc, originalKind s ≠ 2) (m : Fin X.dim → ℤ)
    (hm : ∀ s, originalKind s ≠ 2 → T0.coefficients s m = 0) (t : BasisIndex T0) (ht : updatedKind T0 Tc t0 U t ≠ 2) : updatedCoefficient T0 Tc t0 t m = 0 := by
  by_cases h0 : t = t0
  · rw [h0, updatedCoefficient_pivot_apply]
    exact Finset.sum_eq_zero (fun s hs => hm s (hTc s hs))
  · rw [updatedCoefficient_of_ne T0 Tc t0 h0]
    exact hm t (originalKind_ne_two_of_updatedKind T0 Tc t0 h0 ht)

end

theorem coordinates_nonneg_iff_originalKind {X : ToricChart k K} (T0 : ToricBasis X) (m : Fin X.dim → ℤ) :
    ((∀ i, 0 ≤ T0.coordShifted i m) ∧ ∀ j, 0 ≤ T0.unitShifted j m) ↔ ∀ s : BasisIndex T0, originalKind s ≠ 2 → 0 ≤ T0.coefficients s m := by
  constructor
  · rintro ⟨h1, h2⟩ s hs
    rcases s with i | j | l
    · exact h1 i
    · exact h2 j
    · exact absurd rfl hs
  · intro h
    exact ⟨fun i => h (.inl i) (show (0 : Fin 3) ≠ 2 by decide), fun j => h (.inr (.inl j)) (show (1 : Fin 3) ≠ 2 by decide)⟩

theorem originalCoefficients_eq_zero {X : ToricChart k K} (T0 : ToricBasis X) (m : Fin X.dim → ℤ) :
    ((∀ i, T0.coordShifted i m = 0) ∧ ∀ j, T0.unitShifted j m = 0) → ∀ s : BasisIndex T0, originalKind s ≠ 2 → T0.coefficients s m = 0 := by
  rintro ⟨h1, h2⟩ s hs
  rcases s with i | j | l
  · exact h1 i
  · exact h2 j
  · exact absurd rfl hs

theorem mem_weightZeroMonoid_iff_originalKind {X : ToricChart k K} (T0 : ToricBasis X) (m : Fin X.dim → ℤ) :
    m ∈ T0.exponentSet ↔ X.weight m = 0 ∧ ∀ s : BasisIndex T0, originalKind s ≠ 2 → 0 ≤ T0.coefficients s m := by
  rw [ToricBasis.exponentSet]
  exact Iff.and Iff.rfl (coordinates_nonneg_iff_originalKind T0 m)

end Desingularization.WeakFactorization.ToricBasisUpdate
