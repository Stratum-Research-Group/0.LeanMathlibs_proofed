import Desingularization.SemistableReduction.EquivariantFamilies.SingleEquationPresentation
import Desingularization.HenselianFunctions.HenselianFunctionOverconvergence
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin Ch.c) (u : Desingularization.AbsorbingWords.RealHahnSeries κ)

noncomputable abbrev valuationAdjoin (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (u : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Valuation (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ℝ≥0 := Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)

theorem mem_valuationAdjoin_integer_iff {x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))} :
    x ∈ (valuationAdjoin K u).integer ↔ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1 := by
  change Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) _ x ≤ 1 ↔ _
  rw [Desingularization.restrict, Valuation.comap_apply, normValuation_apply, ← NNReal.coe_le_coe]
  simp

theorem valuationAdjoin_apply (x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) :
    ((valuationAdjoin K u x : ℝ≥0) : ℝ) = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  change ((Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) _ x : ℝ≥0) : ℝ) = _
  rw [Desingularization.restrict, Valuation.comap_apply, normValuation_apply]
  simp

variable {u} in
noncomputable def toInteger (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (valuationAdjoin K u).integer :=
  ⟨⟨x, hx⟩, (mem_valuationAdjoin_integer_iff u).2 hv⟩

abbrev ValuationIntegerPolynomialRing (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (u : Desingularization.AbsorbingWords.RealHahnSeries κ) := MvPolynomial (Fin 1) (valuationAdjoin K u).integer

noncomputable abbrev maxIdealPolynomial (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (u : Desingularization.AbsorbingWords.RealHahnSeries κ) : Ideal (ValuationIntegerPolynomialRing K u) :=
  Desingularization.HenselianFunctions.maximalIdealMvPolynomial (valuationAdjoin K u) (valuationAdjoin K u).integer 1

theorem C_mem_maxIdealPolynomial_of_norm_lt_one (x : (valuationAdjoin K u).integer) (hx : ‖x.1.1‖ < 1) :
    (C x : ValuationIntegerPolynomialRing K u) ∈ maxIdealPolynomial K u := by
  refine Ideal.subset_span ⟨x, ?_, rfl⟩
  rw [← NNReal.coe_lt_coe, valuationAdjoin_apply]
  simpa using hx

noncomputable def coeIntegerHom : (valuationAdjoin K u).integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  ((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp
    (valuationAdjoin K u).integer.subtype

theorem coeIntegerHom_apply (x : (valuationAdjoin K u).integer) : coeIntegerHom u x = x.1.1 := rfl

theorem coeIntegerHom_injective : Function.Injective (coeIntegerHom (K := K) u) := fun x y h =>
  Subtype.ext (Subtype.ext h)

variable (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1)

noncomputable def algebraMapToInteger : k →+* (valuationAdjoin K u).integer :=
  (algebraMap k (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))).codRestrict (valuationAdjoin K u).integer
    fun c => (mem_valuationAdjoin_integer_iff u).2 (htriv c)

theorem coeIntegerHom_algebraMapToInteger (c : k) : coeIntegerHom (K := K) u (algebraMapToInteger u htriv c) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c := rfl

theorem coordinates_mem_sup_adjoin (l : Ch.CoordinateIndex) : Ch.coordinates l ∈ K ⊔ k⟮u⟯ := le_sup_adjoin u (localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch l))

theorem norm_coordinates_le_one (l : Ch.CoordinateIndex) : ‖Ch.coordinates l‖ ≤ 1 := norm_le_one_of_mem_localRing Ch (coordinates_mem_localRing Ch l)

noncomputable def coordinatesInInteger (l : Ch.CoordinateIndex) : (valuationAdjoin K u).integer := toInteger (Ch.coordinates l) (coordinates_mem_sup_adjoin Ch u l) (norm_coordinates_le_one Ch l)

noncomputable def coordinateEval : MvPolynomial Ch.CoordinateIndex k →+* (valuationAdjoin K u).integer := eval₂Hom (algebraMapToInteger u htriv) (coordinatesInInteger Ch u)

theorem coeIntegerHom_comp_coordinateEval : (coeIntegerHom u).comp (coordinateEval Ch u htriv) = (aeval Ch.coordinates : MvPolynomial Ch.CoordinateIndex k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp [coordinateEval, coeIntegerHom_algebraMapToInteger]
  · simp [coordinateEval, coordinatesInInteger, toInteger, coeIntegerHom_apply]

variable {u} in
noncomputable def shiftedCoordinates (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) (l : Ch.CoordinateIndex) :
    ValuationIntegerPolynomialRing K u :=
  C (coordinatesInInteger Ch u l) + if l = Sum.inr (Sum.inl j) then C (toInteger (e * u) he he') * X 0 else 0

variable {u} in
noncomputable def shiftedCoordinateEval (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) :
    MvPolynomial Ch.CoordinateIndex k →+* ValuationIntegerPolynomialRing K u :=
  eval₂Hom ((C : (valuationAdjoin K u).integer →+* ValuationIntegerPolynomialRing K u).comp (algebraMapToInteger u htriv)) (shiftedCoordinates Ch j e he he')

theorem mk_comp_shiftedCoordinateEval (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    (Ideal.Quotient.mk (maxIdealPolynomial K u)).comp (shiftedCoordinateEval Ch j htriv e he he'.le) =
      (Ideal.Quotient.mk (maxIdealPolynomial K u)).comp ((C : (valuationAdjoin K u).integer →+* ValuationIntegerPolynomialRing K u).comp (coordinateEval Ch u htriv)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp [shiftedCoordinateEval, coordinateEval]
  · simp only [shiftedCoordinateEval, coordinateEval, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', shiftedCoordinates]
    rw [RingHom.map_add]
    split_ifs
    · have : (C (toInteger (e * u) he he'.le) * X 0 : ValuationIntegerPolynomialRing K u) ∈ maxIdealPolynomial K u :=
        Ideal.mul_mem_right _ _ (C_mem_maxIdealPolynomial_of_norm_lt_one u _ he')
      rw [Ideal.Quotient.eq_zero_iff_mem.2 this, add_zero]
    · rw [map_zero, add_zero]

theorem ringHom_eval_eq_eval_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (q : Polynomial R) (y : R) :
    g (q.eval y) = (q.map g).eval (g y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem mk_eval_map_shiftedCoordinateEval (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1)
    (p : Polynomial (MvPolynomial Ch.CoordinateIndex k)) (y : (valuationAdjoin K u).integer) :
    Ideal.Quotient.mk (maxIdealPolynomial K u) ((p.map (shiftedCoordinateEval Ch j htriv e he he'.le)).eval (C y)) =
      Ideal.Quotient.mk (maxIdealPolynomial K u) (C ((p.map (coordinateEval Ch u htriv)).eval y)) := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, mk_comp_shiftedCoordinateEval Ch j u htriv e he he']
  have := ringHom_eval_eq_eval_map ((Ideal.Quotient.mk (maxIdealPolynomial K u)).comp (C : (valuationAdjoin K u).integer →+* ValuationIntegerPolynomialRing K u))
    (p.map (coordinateEval Ch u htriv)) y
  rw [Polynomial.map_map] at this
  exact this.symm

section
variable {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G)
include hstd

theorem root_mem_localRing : θ ∈ Ch.R := by
  rw [hstd.2.2.2.2]
  exact ⟨θ, Algebra.subset_adjoin (mem_insert _ _), 1, one_mem _, by simp, by simp⟩

theorem root_mem_sup_adjoin : θ ∈ K ⊔ k⟮u⟯ := le_sup_adjoin u (localRing_le_toSubalgebra Ch (root_mem_localRing Ch hstd))

theorem norm_root_le_one : ‖θ‖ ≤ 1 := norm_le_one_of_mem_localRing Ch (root_mem_localRing Ch hstd)

noncomputable def rootInInteger : (valuationAdjoin K u).integer := toInteger θ (root_mem_sup_adjoin Ch u hstd) (norm_root_le_one Ch hstd)

theorem coeIntegerHom_eval_map_coordinateEval (p : Polynomial (MvPolynomial Ch.CoordinateIndex k)) :
    coeIntegerHom u ((p.map (coordinateEval Ch u htriv)).eval (rootInInteger Ch u hstd)) =
      (p.map (aeval Ch.coordinates : MvPolynomial Ch.CoordinateIndex k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).toRingHom).eval θ := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, coeIntegerHom_comp_coordinateEval]
  rfl

theorem eval_map_coordinateEval_rootInInteger_eq_zero : (G.map (coordinateEval Ch u htriv)).eval (rootInInteger Ch u hstd) = 0 := by
  apply coeIntegerHom_injective u
  rw [coeIntegerHom_eval_map_coordinateEval Ch u htriv hstd, map_zero]
  exact hstd.2.2.1

theorem norm_derivative_eval_rootInInteger_eq_one : ‖coeIntegerHom u (((Polynomial.derivative G).map (coordinateEval Ch u htriv)).eval (rootInInteger Ch u hstd))‖ = 1 := by
  rw [coeIntegerHom_eval_map_coordinateEval Ch u htriv hstd, ← Polynomial.derivative_map]
  have := hstd.2.2.2.1
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  simpa [normValuation_apply] using this

theorem eval_map_shiftedCoordinateEval_mem_maxIdealPolynomial (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    (G.map (shiftedCoordinateEval Ch j htriv e he he'.le)).eval (C (rootInInteger Ch u hstd)) ∈ maxIdealPolynomial K u := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eval_map_shiftedCoordinateEval Ch j u htriv e he he', eval_map_coordinateEval_rootInInteger_eq_zero Ch u htriv hstd,
    map_zero, map_zero]

theorem exists_mul_derivative_eval_sub_one_mem_maxIdealPolynomial (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    ∃ c : ValuationIntegerPolynomialRing K u, c * (Polynomial.derivative (G.map (shiftedCoordinateEval Ch j htriv e he he'.le))).eval
      (C (rootInInteger Ch u hstd)) - 1 ∈ maxIdealPolynomial K u := by
  have hd : IsUnit (((Polynomial.derivative G).map (coordinateEval Ch u htriv)).eval (rootInInteger Ch u hstd)) := by
    rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
    have h1 := norm_derivative_eval_rootInInteger_eq_one Ch u htriv hstd
    have h2 : ((valuationAdjoin K u (((Polynomial.derivative G).map (coordinateEval Ch u htriv)).eval (rootInInteger Ch u hstd)).1 :
        ℝ≥0) : ℝ) = 1 := by rw [valuationAdjoin_apply]; exact h1
    exact_mod_cast h2
  obtain ⟨du, hdu⟩ := hd
  refine ⟨C (↑du⁻¹ : (valuationAdjoin K u).integer), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, map_mul, Polynomial.derivative_map,
    mk_eval_map_shiftedCoordinateEval Ch j u htriv e he he', ← map_mul, ← map_mul, ← hdu, Units.inv_mul, map_one, map_one,
    sub_self]

noncomputable def shiftedRootPresentation (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    Desingularization.HenselianFunctions.SquareSystemWithApproxRoot (ValuationIntegerPolynomialRing K u) (maxIdealPolynomial K u) :=
  singleEquationPresentation (G.map (shiftedCoordinateEval Ch j htriv e he he'.le)) (C (rootInInteger Ch u hstd)) (eval_map_shiftedCoordinateEval_mem_maxIdealPolynomial Ch j u htriv hstd e he he')
    (exists_mul_derivative_eval_sub_one_mem_maxIdealPolynomial Ch j u htriv hstd e he he')

end
end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
