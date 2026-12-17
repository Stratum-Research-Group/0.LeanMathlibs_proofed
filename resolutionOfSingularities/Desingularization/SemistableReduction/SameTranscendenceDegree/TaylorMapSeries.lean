import Desingularization.SemistableReduction.SameTranscendenceDegree.TaylorHypotheses
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

noncomputable def pointSubalgebra (S : MonomialChart w l) (i : S.CoordinateIndex) (w₀ θ₀ : Ω) : Subalgebra k Ω :=
  localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ₀ (Set.range (updateCoord S i w₀))))

theorem updateCoord_mem_pointSubalgebra (j : S.CoordinateIndex) : updateCoord S i w₀ j ∈ pointSubalgebra S i w₀ θ₀ :=
  mem_centerSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem updatedRoot_mem_pointSubalgebra : θ₀ ∈ pointSubalgebra S i w₀ θ₀ := mem_centerSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem boundaryScaleAt_mem_pointSubalgebra : boundaryScaleAt S i w₀ ∈ pointSubalgebra S i w₀ θ₀ := by
  rcases boundaryScaleAt_eq_or_eq_one S i w₀ with hn | hn <;> rw [hn]
  · have := updateCoord_mem_pointSubalgebra (S := S) (i := i) (w₀ := w₀) (θ₀ := θ₀) i
    rwa [updateCoord_self] at this
  · exact one_mem _

theorem TaylorHypotheses.valuation_le_one_of_mem_pointSubalgebra (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    ∀ x ∈ pointSubalgebra S i w₀ θ₀, w x ≤ 1 := fun _ hx =>
  valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_adjoin hw (by
    rintro y (rfl | ⟨j, rfl⟩)
    · exact h.valuation_updatedRoot_le_one
    · exact h.valuation_updateCoord_le_one j)) hx

noncomputable def pointCoords (S : MonomialChart w l) (i : S.CoordinateIndex) (w₀ θ₀ : Ω) : S.CoordinateIndex → pointSubalgebra S i w₀ θ₀ := fun j => ⟨updateCoord S i w₀ j, updateCoord_mem_pointSubalgebra j⟩

noncomputable def rootPoint (S : MonomialChart w l) (i : S.CoordinateIndex) (w₀ θ₀ : Ω) : pointSubalgebra S i w₀ θ₀ := ⟨θ₀, updatedRoot_mem_pointSubalgebra⟩

noncomputable def coordSeries (S : MonomialChart w l) (i : S.CoordinateIndex) (w₀ θ₀ : Ω) : S.CoordinateIndex → PowerSeries (pointSubalgebra S i w₀ θ₀) :=
  fun j => PowerSeries.C (pointCoords S i w₀ θ₀ j) +
    if j = i then PowerSeries.C (⟨boundaryScaleAt S i w₀, boundaryScaleAt_mem_pointSubalgebra⟩ : pointSubalgebra S i w₀ θ₀) * PowerSeries.X else 0

theorem coe_evalPoint_pointCoords (H : (MvPolynomial S.CoordinateIndex k)[X]) :
    ((evalPoint (pointCoords S i w₀ θ₀) (rootPoint S i w₀ θ₀) H : pointSubalgebra S i w₀ θ₀) : Ω) = evalPoint (updateCoord S i w₀) θ₀ H :=
  (evalPoint_eq_coe_evalPoint_subalgebra _ updateCoord_mem_pointSubalgebra updatedRoot_mem_pointSubalgebra H).symm

theorem constantCoeff_coordSeries (j : S.CoordinateIndex) :
    PowerSeries.constantCoeff (coordSeries S i w₀ θ₀ j) = pointCoords S i w₀ θ₀ j := by
  by_cases hj : j = i <;> simp [coordSeries, hj]

theorem TaylorHypotheses.exists_series_root_constantCoeff (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    ∃ Th, evalPoint (coordSeries S i w₀ θ₀) Th G = 0 ∧ PowerSeries.constantCoeff Th = rootPoint S i w₀ θ₀ :=
  exists_evalPoint_eq_zero_of_isUnit_derivative h.std.1 (pointCoords S i w₀ θ₀) (rootPoint S i w₀ θ₀)
    (Subtype.ext (by rw [coe_evalPoint_pointCoords, h.evalPoint_updateCoord_eq_zero]; rfl))
    (centerSubalgebra_isUnit_of_valuation_eq_one _ (by rw [coe_evalPoint_pointCoords]; exact h.valuation_evalPoint_updateCoord_eq_one hw h.valuation_evalPoint_derivative_eq_one)) _ constantCoeff_coordSeries

noncomputable def TaylorHypotheses.rootSeries (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : PowerSeries (pointSubalgebra S i w₀ θ₀) :=
  Classical.choose (h.exists_series_root_constantCoeff hw)

theorem TaylorHypotheses.evalPoint_rootSeries_eq_zero (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    evalPoint (coordSeries S i w₀ θ₀) (h.rootSeries hw) G = 0 := (Classical.choose_spec (h.exists_series_root_constantCoeff hw)).1

theorem TaylorHypotheses.constantCoeff_rootSeries (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    PowerSeries.constantCoeff (h.rootSeries hw) = rootPoint S i w₀ θ₀ := (Classical.choose_spec (h.exists_series_root_constantCoeff hw)).2

theorem TaylorHypotheses.constantCoeff_evalPoint_coordSeries (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (H : (MvPolynomial S.CoordinateIndex k)[X]) :
    PowerSeries.constantCoeff (evalPoint (coordSeries S i w₀ θ₀) (h.rootSeries hw) H) = evalPoint (pointCoords S i w₀ θ₀) (rootPoint S i w₀ θ₀) H := by
  rw [constantCoeff_evalPoint, h.constantCoeff_rootSeries,
    show (fun j => PowerSeries.constantCoeff (coordSeries S i w₀ θ₀ j)) = pointCoords S i w₀ θ₀ from
      _root_.funext constantCoeff_coordSeries]

theorem TaylorHypotheses.evalLiftCondition (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    EvalLiftCondition w S.coordinates θ G (coordSeries S i w₀ θ₀) (h.rootSeries hw) where
  indep := h.indep
  monic := h.std.1
  irr := h.std.2.1
  root := h.evalPoint_eq_zero
  root' := h.evalPoint_rootSeries_eq_zero hw
  unit H h1 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h.constantCoeff_evalPoint_coordSeries]
    exact centerSubalgebra_isUnit_of_valuation_eq_one _ (by rw [coe_evalPoint_pointCoords]; exact h.valuation_evalPoint_updateCoord_eq_one hw h1)

noncomputable def TaylorHypotheses.taylorMapCoeffs (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    S.R →ₐ[k] PowerSeries (pointSubalgebra S i w₀ θ₀) :=
  (liftAlgHom (h.evalLiftCondition hw)).comp (Subalgebra.equivOfEq _ _ h.std.2.2.2.2).toAlgHom

noncomputable def TaylorHypotheses.taylorMap (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : S.R →ₐ[k] PowerSeries Ω :=
  (PowerSeries.mapAlgHom (pointSubalgebra S i w₀ θ₀).val).comp (h.taylorMapCoeffs hw)

theorem TaylorHypotheses.taylorMapCoeffs_mul_evalPoint_eq (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (x : S.R)
    {H1 H2 : (MvPolynomial S.CoordinateIndex k)[X]} (h2 : w (evalPoint S.coordinates θ H2) = 1) (hx : (x : Ω) * evalPoint S.coordinates θ H2 = evalPoint S.coordinates θ H1) :
    h.taylorMapCoeffs hw x * evalPoint (coordSeries S i w₀ θ₀) (h.rootSeries hw) H2 = evalPoint (coordSeries S i w₀ θ₀) (h.rootSeries hw) H1 :=
  liftAlgHom_mul_evalPoint (h.evalLiftCondition hw) _ h2 hx

theorem TaylorHypotheses.taylorMapCoeffs_coordinates (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (j : S.CoordinateIndex) (g : S.R)
    (hg : (g : Ω) = S.coordinates j) : h.taylorMapCoeffs hw g = coordSeries S i w₀ θ₀ j := by
  have := h.taylorMapCoeffs_mul_evalPoint_eq hw g (H1 := Polynomial.C (MvPolynomial.X j)) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, evalPoint_C, MvPolynomial.aeval_X, hg])
  rwa [map_one, mul_one, evalPoint_C, MvPolynomial.aeval_X] at this

theorem TaylorHypotheses.taylorMapCoeffs_root (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) (hg : (g : Ω) = θ) :
    h.taylorMapCoeffs hw g = h.rootSeries hw := by
  have := h.taylorMapCoeffs_mul_evalPoint_eq hw g (H1 := Polynomial.X) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, evalPoint_X, hg])
  rwa [map_one, mul_one, evalPoint_X] at this

theorem TaylorHypotheses.coeff_taylorMap (h : TaylorHypotheses S θ G i w₀ θ₀ U') (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) (n : ℕ) :
    PowerSeries.coeff n (h.taylorMap hw g) = ((PowerSeries.coeff n (h.taylorMapCoeffs hw g) : pointSubalgebra S i w₀ θ₀) : Ω) := by
  simp [TaylorHypotheses.taylorMap, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
