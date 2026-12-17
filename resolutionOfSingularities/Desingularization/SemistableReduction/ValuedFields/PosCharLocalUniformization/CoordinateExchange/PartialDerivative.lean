import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ChartRelation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

section
variable {Ω : Type*} [Field Ω] {σ : Type*}

theorem pderiv_integral_coeff {A : Subring Ω} {F : MvPolynomial σ Ω} (hF : F ∈ chartResidueMap σ A) (j : σ) :
    MvPolynomial.pderiv j F ∈ chartResidueMap σ A := by
  obtain ⟨G, rfl⟩ := hF
  exact ⟨MvPolynomial.pderiv j G, by simp [MvPolynomial.pderiv_map]⟩

end

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem pderiv_one_sub_eq {ι : Type} {φ : ι → MvPolynomial (Fin 3) Ω} (hφ : ∀ j, MvPolynomial.pderiv 1 (φ j) = 0)
    (y : Fin 3 → Ω) (H : (MvPolynomial ι (valuationRing k w))[X]) :
    MvPolynomial.eval y (MvPolynomial.pderiv 1 (chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) H)) =
      (derivative (H.map (MvPolynomial.aeval (fun j => MvPolynomial.eval y (φ j))).toRingHom)).eval (y 1) := by
  have hC : ∀ c : MvPolynomial ι (valuationRing k w), MvPolynomial.pderiv 1 (chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.C c)) = 0 := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp [chartSubring]
    | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [Polynomial.C_mul, map_mul, Derivation.leibniz, hp]
      have : chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.C (MvPolynomial.X j)) = φ j := by simp [chartSubring]
      rw [this, hφ]; simp
  induction H using Polynomial.induction_on with
  | C c => simp only [hC c, map_zero, Polynomial.map_C, derivative_C, eval_zero]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, derivative_add, eval_add] at *; rw [hp, hq]
  | monomial n c ih =>
    have e : (Polynomial.C c * Polynomial.X ^ (n + 1) : (MvPolynomial ι (valuationRing k w))[X]) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    have hX : chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.X : (MvPolynomial ι (valuationRing k w))[X]) = MvPolynomial.X 1 := by
      simp [chartSubring]
    rw [e, map_mul, hX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X]
    simp only [Polynomial.map_mul, Polynomial.map_X, derivative_mul, derivative_X, eval_add, eval_mul,
      eval_X, eval_one, map_add, map_mul, MvPolynomial.eval_X, Pi.single_eq_same, map_one] at *
    rw [ih, eval_sub_eq]
    simp [hX]; ring

theorem algHom_pderiv_one {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (o : Option S.Index) :
    MvPolynomial.pderiv 1 (chartValuationMap S i o) = 0 := by
  classical
  rcases o with _ | j
  · simp [chartValuationMap, MvPolynomial.pderiv_X]
  · by_cases hj : j = i <;> simp [chartValuationMap, hj, MvPolynomial.pderiv_X]

theorem sub_algHom_apply_integral {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (ht : ∀ j, w (S.parameter j) ≤ 1)
    (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    chartSubring (R := valuationRing k w) (chartValuationMap S i) (MvPolynomial.X 1) H ∈ chartResidueMap (Fin 3) w.integer := by
  classical
  refine sub_mem_integers (fun a => (Valuation.mem_integer_iff _ _).2 a.2) (fun o => ?_) (integral_X _ _) H
  rcases o with _ | j
  · exact integral_X _ _
  · by_cases hj : j = i
    · simpa [chartValuationMap, hj] using integral_X (σ := Fin 3) w.integer 0
    · simpa [chartValuationMap, hj] using integral_C (σ := Fin 3) ((Valuation.mem_integer_iff _ _).2 (ht j))

theorem sub_algHom_apply_field {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (T : Ω)
    (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    chartSubring (R := valuationRing k w) (chartValuationMap S i) (MvPolynomial.X 1) H ∈
      chartResidueMap (Fin 3) (IntermediateField.adjoin k (grading S i T)).toSubalgebra.toSubring := by
  classical
  refine sub_mem_integers (fun a => ?_) (fun o => ?_) (integral_X _ _) H
  · exact (IntermediateField.adjoin k (grading S i T)).algebraMap_mem (a : k)
  rcases o with _ | j
  · exact integral_X _ _
  · by_cases hj : j = i
    · simpa [chartValuationMap, hj] using integral_X (σ := Fin 3) (IntermediateField.adjoin k (grading S i T)).toSubalgebra.toSubring 0
    · simpa [chartValuationMap, hj] using integral_C (σ := Fin 3)
        (A := (IntermediateField.adjoin k (grading S i T)).toSubalgebra.toSubring)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
