import Mathlib

open Polynomial

namespace LargeCharacteristic

variable {R : Type*} [CommRing R]

theorem pointPower_mem_pow (I : Ideal R) {f : R[X]} (hf : f.Monic) (c : R) {μ : ℕ}
    (hdeg : f.natDegree = μ)
    (ha : ∀ l, 1 ≤ l → l ≤ μ → (taylor c f).coeff (μ - l) ∈ I ^ l) :
    f ∈ (Ideal.map C I ⊔ Ideal.span {X - C c}) ^ μ := by
  set J : Ideal R[X] := Ideal.map C I ⊔ Ideal.span {X - C c}
  have hcomp : f = (taylor c f).comp (X - C c) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hXc : X - C c ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  rw [hcomp, comp_eq_sum_left]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hmμ : m ≤ μ := by
    have := le_natDegree_of_mem_supp m hm
    rwa [natDegree_taylor, hdeg] at this
  rcases eq_or_lt_of_le hmμ with rfl | hlt
  · have h1 : (taylor c f).coeff m = 1 := by
      rw [← hdeg, coeff_taylor_natDegree]
      exact hf
    simp only [h1, map_one, one_mul]
    exact Ideal.pow_mem_pow hXc m
  · have hl : (taylor c f).coeff m ∈ I ^ (μ - m) := by
      have := ha (μ - m) (by omega) (by omega)
      rwa [show μ - (μ - m) = m by omega] at this
    have hC : C ((taylor c f).coeff m) ∈ J ^ (μ - m) := by
      have h' : C ((taylor c f).coeff m) ∈ (Ideal.map C I) ^ (μ - m) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hl
      exact Ideal.pow_right_mono le_sup_left _ h'
    have := Ideal.mul_mem_mul hC (Ideal.pow_mem_pow hXc m)
    rwa [← pow_add, show μ - m + m = μ by omega] at this

section Filtration

variable {A : Type*} [CommRing A]

def pointPowerFiltration (J : Ideal A) (m : ℕ) : Ideal (PowerSeries A) where
  carrier := {h | ∀ l, PowerSeries.coeff l h ∈ J ^ (m - l)}
  add_mem' := fun ha hb l => by
    simpa only [map_add] using add_mem (ha l) (hb l)
  zero_mem' := fun l => by simp
  smul_mem' := fun r h hh l => by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact Ideal.pow_le_pow_right (by omega) (hh x.2)

theorem pointPowerFiltration_mul_le (J : Ideal A) (a b : ℕ) :
    pointPowerFiltration J a * pointPowerFiltration J b ≤ pointPowerFiltration J (a + b) := by
  refine Ideal.mul_le.2 fun h₁ h₁m h₂ h₂m l => ?_
  rw [PowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have := Ideal.mul_mem_mul (h₁m x.1) (h₂m x.2)
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

theorem pointPowerFiltration_pow_le (J : Ideal A) (μ : ℕ) :
    pointPowerFiltration J 1 ^ μ ≤ pointPowerFiltration J μ := by
  induction μ with
  | zero =>
    intro h _ l
    simp
  | succ μ ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono_left ih).trans (pointPowerFiltration_mul_le J μ 1)

theorem pointPower_coeff_mem (J : Ideal A) (T : A →+* PowerSeries A)
    (hT : ∀ g, PowerSeries.constantCoeff (T g) = g) {g : A} {μ : ℕ} (hg : g ∈ J ^ μ) (l : ℕ) :
    PowerSeries.coeff l (T g) ∈ J ^ (μ - l) := by
  have h1 : Ideal.map T J ≤ pointPowerFiltration J 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa [hT a] using ha
    · simp [show 1 - l = 0 by omega]
  have hmem : T g ∈ Ideal.map T J ^ μ := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem T hg
  exact pointPowerFiltration_pow_le J μ (Ideal.pow_right_mono h1 μ hmem) l

end Filtration

end LargeCharacteristic
