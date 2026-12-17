import Mathlib
open scoped BigOperators
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange

section
variable {Ω : Type*} [CommRing Ω] {σ : Type*}

noncomputable def chartResidueMap (σ : Type*) (A : Subring Ω) : Subring (MvPolynomial σ Ω) := (MvPolynomial.map A.subtype).range

theorem integral_coeff {A : Subring Ω} {F : MvPolynomial σ Ω} (hF : F ∈ chartResidueMap σ A) (d) : F.coeff d ∈ A := by
  obtain ⟨G, rfl⟩ := hF
  rw [MvPolynomial.coeff_map]
  exact (G.coeff d).2

theorem integral_C {A : Subring Ω} {a : Ω} (ha : a ∈ A) : MvPolynomial.C a ∈ chartResidueMap σ A :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by simp⟩

theorem integral_X (A : Subring Ω) (n : σ) : MvPolynomial.X n ∈ chartResidueMap σ A :=
  ⟨MvPolynomial.X n, by simp⟩

end

section
variable {R : Type*} [CommRing R] {Ω : Type*} [CommRing Ω] [Algebra R Ω] {ι σ : Type*}

noncomputable def chartSubring (φ : ι → MvPolynomial σ Ω) (Xv : MvPolynomial σ Ω) :
    (MvPolynomial ι R)[X] →+* MvPolynomial σ Ω :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap R Ω)) φ) Xv

theorem eval_C_sub (φ : ι → MvPolynomial σ Ω) (y : σ → Ω) (c : MvPolynomial ι R) :
    MvPolynomial.eval y (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap R Ω)) φ c) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval y (φ j)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]

theorem eval_sub_eq (φ : ι → MvPolynomial σ Ω) (Xv : MvPolynomial σ Ω) (y : σ → Ω) (H : (MvPolynomial ι R)[X]) :
    MvPolynomial.eval y (chartSubring φ Xv H) =
      (H.map (MvPolynomial.aeval (fun j => MvPolynomial.eval y (φ j))).toRingHom).eval (MvPolynomial.eval y Xv) := by
  simp only [Polynomial.eval_map, chartSubring, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun c => eval_C_sub φ y c

theorem sub_mem_integers {A : Subring Ω} (hR : ∀ a : R, algebraMap R Ω a ∈ A) {φ : ι → MvPolynomial σ Ω}
    (hφ : ∀ j, φ j ∈ chartResidueMap σ A) {Xv : MvPolynomial σ Ω} (hX : Xv ∈ chartResidueMap σ A) (H : (MvPolynomial ι R)[X]) :
    chartSubring φ Xv H ∈ chartResidueMap σ A := by
  have hC : ∀ c : MvPolynomial ι R, chartSubring φ Xv (Polynomial.C c) ∈ chartResidueMap σ A := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simpa [chartSubring] using integral_C (σ := σ) (hR a)
    | add p q hp hq => rw [Polynomial.C_add, map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [Polynomial.C_mul, map_mul]
      refine mul_mem hp ?_
      simpa [chartSubring] using hφ j
  induction H using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow]
    refine mul_mem (hC c) (pow_mem ?_ _)
    simpa [chartSubring] using hX

end

section
variable {Ω : Type*} [Field Ω]

noncomputable def chartHom (N : ℕ) (L : MvPolynomial (Fin 2) Ω) (F : MvPolynomial (Fin 3) Ω) : MvPolynomial (Fin 2) Ω :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * L ^ (N - m 2)

theorem eval_ringHom_apply (N : ℕ) (L : MvPolynomial (Fin 2) Ω) (F : MvPolynomial (Fin 3) Ω)
    (hN : ∀ m ∈ F.support, m 2 ≤ N) (y : Fin 2 → Ω) (hL : MvPolynomial.eval y L ≠ 0) :
    MvPolynomial.eval y (chartHom N L F) = MvPolynomial.eval y L ^ N *
      MvPolynomial.eval ![y 0, y 1, (MvPolynomial.eval y L)⁻¹] F := by
  rw [chartHom, MvPolynomial.eval_eq' ![y 0, y 1, _] F, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [pow_sub₀ _ hL (hN m hm)]
  ring

theorem ringHom_apply_mem {A : Subring Ω} (N : ℕ) {L : MvPolynomial (Fin 2) Ω} (hL : L ∈ chartResidueMap (Fin 2) A)
    {F : MvPolynomial (Fin 3) Ω} (hF : ∀ m, F.coeff m ∈ A) : chartHom N L F ∈ chartResidueMap (Fin 2) A :=
  sum_mem fun m _ => mul_mem (mul_mem (mul_mem (integral_C (hF m)) (pow_mem (integral_X A 0) _))
    (pow_mem (integral_X A 1) _)) (pow_mem hL _)

theorem exists_valuation_bound (F : MvPolynomial (Fin 3) Ω) : ∃ N, ∀ m ∈ F.support, m 2 ≤ N :=
  ⟨F.support.sup fun m => m 2, fun m hm => Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 2) hm⟩

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
