import Desingularization.SemistableReduction.StableCharts.CoordinateLineRingInclusion
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L}

theorem map_eval_eq_eval_map {R : Type u} [CommRing R] (φ : R →+* Ω) (Q : Polynomial R) (x : R) :
    φ (Q.eval x) = (Q.map φ).eval (φ x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

noncomputable def coeffMappedPolynomial (A : FormalFlow L) : Polynomial (axisRing A) := A.G.map (MvPolynomial.aeval (axisCoordinate A)).toRingHom

theorem coeffMappedPolynomial_map : (coeffMappedPolynomial A).map (axisRingInclusion A).toRingHom = A.G.map (MvPolynomial.aeval fun i => ((A.tt i : L) : Ω)).toRingHom := by
  rw [coeffMappedPolynomial, Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp [axisRingInclusion_apply, axisCoordinate]

theorem coeffMappedPolynomial_eval_axisPrimitiveElement : (coeffMappedPolynomial A).eval (axisPrimitiveElement A) = 0 := by
  apply axisRingInclusion_injective A
  have h := map_eval_eq_eval_map (axisRingInclusion A).toRingHom (coeffMappedPolynomial A) (axisPrimitiveElement A)
  rw [coeffMappedPolynomial_map] at h
  rw [map_zero]
  refine h.trans ?_
  exact A.G_root

theorem norm_derivative_coeffMappedPolynomial_eval_eq_one : ‖axisRingInclusion A ((derivative (coeffMappedPolynomial A)).eval (axisPrimitiveElement A))‖ = 1 := by
  have h := map_eval_eq_eval_map (axisRingInclusion A).toRingHom (derivative (coeffMappedPolynomial A)) (axisPrimitiveElement A)
  rw [← Polynomial.derivative_map, coeffMappedPolynomial_map] at h
  have h' : axisRingInclusion A ((derivative (coeffMappedPolynomial A)).eval (axisPrimitiveElement A)) = _ := h
  rw [h']
  exact A.G_unit

theorem ringHom_axisPrimitiveElement_eq_of_norm_sub_lt_one (ψ₁ ψ₂ : axisRing A →+* Ω) (hk : ∀ c : k, ψ₁ (algebraMap k _ c) = ψ₂ (algebraMap k _ c))
    (ht : ∀ i, ψ₁ (axisCoordinate A i) = ψ₂ (axisCoordinate A i)) (hb : ∀ f, ‖ψ₁ f‖ ≤ 1) (hb2 : ‖ψ₂ (axisPrimitiveElement A)‖ ≤ 1)
    (hn : ‖ψ₂ (axisPrimitiveElement A) - ψ₁ (axisPrimitiveElement A)‖ < 1) : ψ₁ (axisPrimitiveElement A) = ψ₂ (axisPrimitiveElement A) := by
  have hA : ∀ q : MvPolynomial (Fin A.D) k,
      ψ₁ (MvPolynomial.aeval (axisCoordinate A) q) = ψ₂ (MvPolynomial.aeval (axisCoordinate A) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact hk c
    | add p q h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | mul_X p i h => rw [map_mul, map_mul, map_mul, h, MvPolynomial.aeval_X, ht i]
  have hcoef : (coeffMappedPolynomial A).map ψ₁ = (coeffMappedPolynomial A).map ψ₂ := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeffMappedPolynomial, Polynomial.coeff_map]
    exact hA _
  have h1 : ((coeffMappedPolynomial A).map ψ₁).eval (ψ₁ (axisPrimitiveElement A)) = 0 := by rw [← map_eval_eq_eval_map, coeffMappedPolynomial_eval_axisPrimitiveElement, map_zero]
  have h2 : ((coeffMappedPolynomial A).map ψ₁).eval (ψ₂ (axisPrimitiveElement A)) = 0 := by rw [hcoef, ← map_eval_eq_eval_map, coeffMappedPolynomial_eval_axisPrimitiveElement, map_zero]
  have hc : ∀ i, ‖((coeffMappedPolynomial A).map ψ₁).coeff i‖ ≤ 1 := fun i => by rw [Polynomial.coeff_map]; exact hb _
  set u := (derivative (coeffMappedPolynomial A)).eval (axisPrimitiveElement A) with hu
  have hu1 : ‖axisRingInclusion A u‖ = 1 := norm_derivative_coeffMappedPolynomial_eval_eq_one
  have hu0 : axisRingInclusion A u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hinv : (axisRingInclusion A u)⁻¹ ∈ A.Sg := inv_mem_localSubalgebra_of_norm_eq_one A u.2 hu1
  let ui : axisRing A := ⟨(u : L)⁻¹, by
    show (((u : L)⁻¹ : L) : Ω) ∈ A.Sg
    rw [IntermediateField.coe_inv]; exact hinv⟩
  have huu : u * ui = 1 := by
    apply axisRingInclusion_injective A
    rw [map_mul, map_one]
    show axisRingInclusion A u * (axisRingInclusion A u)⁻¹ = 1
    exact mul_inv_cancel₀ hu0
  have hd : ‖(derivative ((coeffMappedPolynomial A).map ψ₁)).eval (ψ₁ (axisPrimitiveElement A))‖ = 1 := by
    rw [Polynomial.derivative_map, ← map_eval_eq_eval_map, ← hu]
    have e := congrArg (fun x => ‖x‖) (congrArg ψ₁ huu)
    simp only [map_mul, map_one, norm_mul, norm_one] at e
    refine le_antisymm (hb u) ?_
    calc (1 : ℝ) = ‖ψ₁ u‖ * ‖ψ₁ ui‖ := e.symm
      _ ≤ ‖ψ₁ u‖ * 1 := by gcongr; exact hb ui
      _ = ‖ψ₁ u‖ := mul_one _
  exact (eq_of_eval_eq_zero_of_norm_sub_lt_one hc (hb _) hb2 h1 h2 hd hn).symm

end Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
