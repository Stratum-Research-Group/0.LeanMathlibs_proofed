import Desingularization.SemistableReduction.LevelSubgroups.LiftedRepresentationMatrix
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {S : Type u} [Field S] {m : ℕ}

theorem eq_of_isLowerTriangular_mulVec_eq (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (X Y : Fin m → S) (h : ∀ i, ∑ l, Ω i l * X l = ∑ l, Ω i l * Y l) : X = Y := by
  have hZ : ∀ i, ∑ l, Ω i l * (X l - Y l) = 0 := fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib, h i, sub_self]
  suffices ∀ n : ℕ, ∀ i : Fin m, i.val = n → X i = Y i from funext fun i => this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have h1 := hZ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, Ω i l * (X l - Y l) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hlt | hlt
      · rw [ih l.val (hi ▸ hlt) l rfl, sub_self, mul_zero]
      · rw [htri i l hlt, zero_mul]
    rw [h2, add_zero] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hd i))

variable {κ : Type u} [Field κ]

lemma eval₂_eq_sum_range_of_natDegree_lt (f : κ →+* S) (T : S) (q : Polynomial κ) (N : ℕ) (hN : q.natDegree < N) :
    q.eval₂ f T = ∑ n ∈ Finset.range N, f (q.coeff n) * T ^ n :=
  Polynomial.eval₂_eq_sum_range' f hN T

theorem eq_sum_eval₂_smul_of_isLowerTriangular (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε hε : κ →+* S) (χ T : S)
    (hcanon : ∀ n i i', ∑ l, hε ((γ i l).coeff n) * Ω l i' = χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))
    (r X : Fin m → S) (hX : ∀ i, ∑ i', Ω i i' * X i' = ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i') :
    ∀ l, X l = ∑ i', (γ l i').eval₂ ε (χ * T) * r i' := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ a b, (γ a b).natDegree < N :=
    ⟨(∑ a, ∑ b, (γ a b).natDegree) + 1, fun a b => Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun b => (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))⟩
  have key := eq_of_isLowerTriangular_mulVec_eq Ω htri hd X (fun l => ∑ i', (γ l i').eval₂ ε (χ * T) * r i') fun i => by
    rw [hX i]
    have eL : ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * ∑ l, hε ((γ i l).coeff n) * Ω l i') * r i' := by
      simp only [eval₂_eq_sum_range_of_natDegree_lt _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have eR : ∑ l, Ω i l * ∑ i', (γ l i').eval₂ ε (χ * T) * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * (χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))) * r i' := by
      simp only [eval₂_eq_sum_range_of_natDegree_lt _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [eL, eR]
    simp only [hcanon]
  intro l
  exact congrFun key l
end
section
variable {R : Type*} [CommRing R] {E S : Type u} [Field E] [Field S] {m : ℕ}

theorem sum_mul_eq_div_pow_mul_sum_of_factors_through (ρ : R →+* E) (ω : R →+* S) (hρω : ∀ a b, ρ a = ρ b → ω a = ω b)
    (a b c d : Fin m → Fin m → R) (u v : R) (hv : ρ v ≠ 0) (hωv : ω v ≠ 0) (n : ℕ)
    (h : ∀ i i', ∑ l, ρ (a i l) * ρ (b l i') = (ρ u / ρ v) ^ n * ∑ l, ρ (c i l) * ρ (d l i')) :
    ∀ i i', ∑ l, ω (a i l) * ω (b l i') = (ω u / ω v) ^ n * ∑ l, ω (c i l) * ω (d l i') := by
  intro i i'
  have h2 : ρ (v ^ n * ∑ l, a i l * b l i') = ρ (u ^ n * ∑ l, c i l * d l i') := by
    simp only [map_mul, map_pow, map_sum]
    rw [h i i', div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hv)]
  have h3 := hρω _ _ h2
  simp only [map_mul, map_pow, map_sum] at h3
  rw [div_pow, div_mul_eq_mul_div, ← h3, mul_div_cancel_left₀ _ (pow_ne_zero n hωv)]
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
