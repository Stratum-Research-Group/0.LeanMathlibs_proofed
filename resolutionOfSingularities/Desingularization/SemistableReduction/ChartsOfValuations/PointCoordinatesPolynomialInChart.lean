import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesCloseSubalgebra
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : MonomialChart w K)

theorem map_eval_eq_eval_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : A[X]) (x : A) :
    φ (p.eval x) = (p.map φ).eval (φ x) := by
  rw [eval_map, eval, hom_eval₂, RingHom.comp_id]

def coordsInChart : C.CoordinateIndex → C.R := fun i => ⟨C.coordinates i, C.coordinates_mem i⟩

variable {C} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]}

theorem theta_mem_localRing (h : C.IsStandardEtale θ G) : θ ∈ C.R := by
  rw [h.2.2.2.2]
  exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))

def thetaInChart (h : C.IsStandardEtale θ G) : C.R := ⟨θ, theta_mem_localRing h⟩

variable (C G) in
noncomputable def polynomialInChart : C.R[X] := G.map (MvPolynomial.aeval (coordsInChart C)).toRingHom

variable (C) in
theorem val_comp_aeval_coordsInChart : (C.R.val.toRingHom.comp (MvPolynomial.aeval (R := k) (coordsInChart C)).toRingHom) =
    (MvPolynomial.aeval (R := k) C.coordinates).toRingHom := by
  refine RingHom.ext fun p => ?_
  change C.R.val (MvPolynomial.aeval (coordsInChart C) p) = MvPolynomial.aeval C.coordinates p
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem polynomialInChart_coeff_mem_adjoin (i : ℕ) : (polynomialInChart C G).coeff i ∈ Algebra.adjoin k (Set.range (coordsInChart C)) := by
  rw [polynomialInChart, coeff_map, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem polynomialInChart_eval_thetaInChart (h : C.IsStandardEtale θ G) : (polynomialInChart C G).eval (thetaInChart h) = 0 := by
  apply Subtype.ext
  have e1 := map_eval_eq_eval_map C.R.val.toRingHom (polynomialInChart C G) (thetaInChart h)
  have e2 : (polynomialInChart C G).map C.R.val.toRingHom = G.map (MvPolynomial.aeval C.coordinates).toRingHom := by
    rw [polynomialInChart, Polynomial.map_map, val_comp_aeval_coordsInChart C]
  rw [e2] at e1
  exact e1.trans h.2.2.1

theorem valuation_derivative_polynomialInChart_eval_eq_one (h : C.IsStandardEtale θ G) : w (((derivative (polynomialInChart C G)).eval (thetaInChart h) : C.R) : Ω) = 1 := by
  have e1 := map_eval_eq_eval_map C.R.val.toRingHom (derivative (polynomialInChart C G)) (thetaInChart h)
  have e2 : (derivative (polynomialInChart C G)).map C.R.val.toRingHom =
      derivative (G.map (MvPolynomial.aeval C.coordinates).toRingHom) := by
    rw [← derivative_map, polynomialInChart, Polynomial.map_map, val_comp_aeval_coordsInChart C]
  rw [e2] at e1
  have e3 : (((derivative (polynomialInChart C G)).eval (thetaInChart h) : C.R) : Ω) =
      (derivative (G.map (MvPolynomial.aeval C.coordinates).toRingHom)).eval θ := e1
  rw [e3]
  exact h.2.2.2.1

theorem mem_adjoin_thetaInChart_of_coe_mem (h : C.IsStandardEtale θ G) {f : C.R}
    (hf : (f : Ω) ∈ Algebra.adjoin k (insert θ (Set.range C.coordinates))) :
    f ∈ Algebra.adjoin k (insert (thetaInChart h) (Set.range (coordsInChart C))) := by
  have e : insert θ (Set.range C.coordinates) = C.R.val '' (insert (thetaInChart h) (Set.range (coordsInChart C))) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    rfl
  rw [e, Algebra.adjoin_image] at hf
  obtain ⟨g, hg, hgf⟩ := hf
  have hgf' : g = f := Subtype.ext hgf
  rwa [← hgf']

theorem exists_mul_eq_mem_adjoin_thetaInChart (h : C.IsStandardEtale θ G) (f : C.R) : ∃ g h' : C.R,
    g ∈ Algebra.adjoin k (insert (thetaInChart h) (Set.range (coordsInChart C))) ∧
    h' ∈ Algebra.adjoin k (insert (thetaInChart h) (Set.range (coordsInChart C))) ∧ w (h' : Ω) = 1 ∧ f * h' = g := by
  have hf : (f : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range C.coordinates))) := by
    rw [← h.2.2.2.2]
    exact f.2
  obtain ⟨g, hg, h', hh, h1, e⟩ := mem_localizationAtCenterSubalgebra.1 hf
  have hgR : g ∈ C.R := by
    rw [h.2.2.2.2]
    exact le_localizationAtCenterSubalgebra _ hg
  have hhR : h' ∈ C.R := by
    rw [h.2.2.2.2]
    exact le_localizationAtCenterSubalgebra _ hh
  refine ⟨⟨g, hgR⟩, ⟨h', hhR⟩, mem_adjoin_thetaInChart_of_coe_mem h hg, mem_adjoin_thetaInChart_of_coe_mem h hh, h1, Subtype.ext ?_⟩
  have h0 : h' ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  change (f : Ω) * h' = g
  rw [e, div_mul_cancel₀ _ h0]

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot
