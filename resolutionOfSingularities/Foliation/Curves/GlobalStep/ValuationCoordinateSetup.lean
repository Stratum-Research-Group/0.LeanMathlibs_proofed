import Foliation.Curves.GlobalStep.DiscreteValuationSubalgebra

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

structure DivisorialValuationCoordinates (k K : Type*) [Field k] [Field K] [Algebra k K] where
  n : ℕ
  μ : AddValuation K (WithTop ℤ)
  val_algebraMap_eq_zero : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0
  s : K
  val_s_eq_one : μ s = 1
  y : Fin n → K
  val_aeval_y_eq_zero : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

def coordinates : Fin (D.n + 1) → K := Fin.cons D.s D.y

def coordinateField : IntermediateField k K := IntermediateField.adjoin k (Set.range D.coordinates)

def valuationSubalgebra : Subalgebra k K := nonnegValuationSubalgebra D.μ D.val_algebraMap_eq_zero

def coordinateValuationRing : Subalgebra k K := D.coordinateField.toSubalgebra ⊓ D.valuationSubalgebra

theorem mem_valuationSubalgebra (x : K) : x ∈ D.valuationSubalgebra ↔ 0 ≤ D.μ x := Iff.rfl

theorem mem_valuationSubalgebra_iff_mem_top (x : K) : x ∈ D.valuationSubalgebra ↔ x ∈ (⊤ : IntermediateField k K) ∧ 0 ≤ D.μ x := by
  simp [mem_valuationSubalgebra]

theorem mem_coordinateValuationRing (x : K) : x ∈ D.coordinateValuationRing ↔ x ∈ D.coordinateField ∧ 0 ≤ D.μ x := by
  simp [coordinateValuationRing, Algebra.mem_inf, mem_valuationSubalgebra]

theorem coordinateValuationRing_le_valuationSubalgebra : D.coordinateValuationRing ≤ D.valuationSubalgebra := inf_le_right

theorem coordinates_zero : D.coordinates 0 = D.s := rfl

theorem coordinates_succ (j : Fin D.n) : D.coordinates j.succ = D.y j := rfl

theorem aeval_mem_coordinateField (P : MvPolynomial (Fin (D.n + 1)) k) : aeval D.coordinates P ∈ D.coordinateField := by
  have h1 : aeval D.coordinates P ∈ Algebra.adjoin k (Set.range D.coordinates) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ h1

theorem s_mem_coordinateField : D.s ∈ D.coordinateField := IntermediateField.subset_adjoin k _ ⟨0, rfl⟩

theorem y_mem_coordinateField (j : Fin D.n) : D.y j ∈ D.coordinateField := IntermediateField.subset_adjoin k _ ⟨j.succ, rfl⟩

theorem val_aeval_coordinates_nonneg (P : MvPolynomial (Fin (D.n + 1)) k) : 0 ≤ D.μ (aeval D.coordinates P) :=
  val_aeval_finCons_nonneg D.μ D.val_algebraMap_eq_zero D.s D.val_s_eq_one D.y D.val_aeval_y_eq_zero P

theorem aeval_coordinates_eq_pow_mul_unitValue (P : MvPolynomial (Fin (D.n + 1)) k) (hP : P ≠ 0) :
    ∃ m : ℕ, ∃ P' : MvPolynomial (Fin (D.n + 1)) k,
      aeval D.coordinates P = D.s ^ m * aeval D.coordinates P' ∧ D.μ (aeval D.coordinates P') = 0 :=
  aeval_finCons_eq_pow_mul_unitValue D.μ D.val_algebraMap_eq_zero D.s D.val_s_eq_one D.y D.val_aeval_y_eq_zero P hP

theorem algebraicIndependent_coordinates : AlgebraicIndependent k D.coordinates := algebraicIndependent_finCons_of_residually_independent D.μ D.val_algebraMap_eq_zero D.s D.val_s_eq_one D.y D.val_aeval_y_eq_zero

theorem s_ne_zero : D.s ≠ 0 := ne_zero_of_val_eq_one D.μ D.s D.val_s_eq_one

instance isDiscreteValuationRing_coordinateValuationRing : IsDiscreteValuationRing D.coordinateValuationRing :=
  valSubalgebra_isDiscreteValuationRing D.μ D.s D.val_s_eq_one D.coordinateField D.s_mem_coordinateField D.coordinateValuationRing D.mem_coordinateValuationRing

instance isDiscreteValuationRing_valuationSubalgebra : IsDiscreteValuationRing D.valuationSubalgebra :=
  valSubalgebra_isDiscreteValuationRing D.μ D.s D.val_s_eq_one ⊤ (IntermediateField.mem_top) D.valuationSubalgebra D.mem_valuationSubalgebra_iff_mem_top

theorem eq_zpow_mul_div_of_mem_coordinateField (x : K) (hx : x ∈ D.coordinateField) (hx0 : x ≠ 0) :
    ∃ (e : ℤ) (P T : MvPolynomial (Fin (D.n + 1)) k), D.μ (aeval D.coordinates P) = 0 ∧
      D.μ (aeval D.coordinates T) = 0 ∧ x = D.s ^ e * (aeval D.coordinates P / aeval D.coordinates T) := by
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨T, rfl⟩ := ht
  have hP : P ≠ 0 := by rintro rfl; simp at hx0
  have hT : T ≠ 0 := by rintro rfl; simp at hx0
  obtain ⟨α, P', hP1, hP2⟩ := D.aeval_coordinates_eq_pow_mul_unitValue P hP
  obtain ⟨β, T', hT1, hT2⟩ := D.aeval_coordinates_eq_pow_mul_unitValue T hT
  refine ⟨(α : ℤ) - β, P', T', hP2, hT2, ?_⟩
  have hs0 := D.s_ne_zero
  change aeval D.coordinates P / aeval D.coordinates T = _
  rw [hP1, hT1, zpow_sub₀ hs0, zpow_natCast, zpow_natCast]
  have hT' : aeval D.coordinates T' ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hT2; exact WithTop.top_ne_zero hT2
  field_simp

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
