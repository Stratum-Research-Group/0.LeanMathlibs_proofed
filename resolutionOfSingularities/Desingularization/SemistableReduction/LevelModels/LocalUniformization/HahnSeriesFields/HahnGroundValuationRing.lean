import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselSystemOfPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionOverconvergence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PolynomialOverChartRing
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin Ch.c) (u : AbsorbingWords.RealHahnSeriesField κ)

noncomputable abbrev adjoinValuation (K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) (u : AbsorbingWords.RealHahnSeriesField κ) :
    Valuation (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) ℝ≥0 := restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)

theorem mem_integer_iff {x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))} :
    x ∈ (adjoinValuation K u).integer ↔ ‖(x : AbsorbingWords.RealHahnSeriesField κ)‖ ≤ 1 := by
  change restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) _ x ≤ 1 ↔ _
  rw [restrictValuation, Valuation.comap_apply, normValuation_apply, ← NNReal.coe_le_coe]
  simp

theorem adjoinValuation_apply (x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) :
    ((adjoinValuation K u x : ℝ≥0) : ℝ) = ‖(x : AbsorbingWords.RealHahnSeriesField κ)‖ := by
  change ((restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) _ x : ℝ≥0) : ℝ) = _
  rw [restrictValuation, Valuation.comap_apply, normValuation_apply]
  simp

variable {u} in
noncomputable def toValuationRing (x : AbsorbingWords.RealHahnSeriesField κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (adjoinValuation K u).integer :=
  ⟨⟨x, hx⟩, (mem_integer_iff u).2 hv⟩

abbrev ParamPolyRing (K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) (u : AbsorbingWords.RealHahnSeriesField κ) := MvPolynomial (Fin 1) (adjoinValuation K u).integer

noncomputable abbrev maxIdealExtension (K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) (u : AbsorbingWords.RealHahnSeriesField κ) : Ideal (ParamPolyRing K u) :=
  extendedMaximalIdeal (adjoinValuation K u) (adjoinValuation K u).integer 1

theorem C_mem_maxIdealExtension_of_norm_lt_one (x : (adjoinValuation K u).integer) (hx : ‖x.1.1‖ < 1) :
    (C x : ParamPolyRing K u) ∈ maxIdealExtension K u := by
  refine Ideal.subset_span ⟨x, ?_, rfl⟩
  rw [← NNReal.coe_lt_coe, adjoinValuation_apply]
  simpa using hx

noncomputable def valuationRingToField : (adjoinValuation K u).integer →+* AbsorbingWords.RealHahnSeriesField κ :=
  ((K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →+* AbsorbingWords.RealHahnSeriesField κ).comp
    (adjoinValuation K u).integer.subtype

theorem valuationRingToField_apply (x : (adjoinValuation K u).integer) : valuationRingToField u x = x.1.1 := rfl

theorem valuationRingToField_injective : Function.Injective (valuationRingToField (K := K) u) := fun x y h =>
  Subtype.ext (Subtype.ext h)

noncomputable abbrev hahnGroundValuationRing (k κ : Type u) [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] : Subring k :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (AbsorbingWords.RealHahnSeriesField κ))

theorem norm_algebraMap_hahnGroundValuationRing_le_one (c : hahnGroundValuationRing k κ) : ‖algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c‖ ≤ 1 := by
  have h : normValuation (AbsorbingWords.RealHahnSeriesField κ) (algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c) ≤ 1 := c.2
  rw [normValuation_apply] at h
  exact_mod_cast h

abbrev CoordPolyRing : Type u := MvPolynomial (Option Ch.CoordinateIndex) (hahnGroundValuationRing k κ)

noncomputable def unitBallToValuationRing : hahnGroundValuationRing k κ →+* (adjoinValuation K u).integer :=
  ((algebraMap k (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))).comp (hahnGroundValuationRing k κ).subtype).codRestrict (adjoinValuation K u).integer
    fun c => (mem_integer_iff u).2 (norm_algebraMap_hahnGroundValuationRing_le_one c)

theorem valuationRingToField_unitBallToValuationRing (c : hahnGroundValuationRing k κ) : valuationRingToField (K := K) u (unitBallToValuationRing u c) = algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c := rfl

theorem coord_mem_sup_adjoin (l : Ch.CoordinateIndex) : Ch.coord l ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch (coord_mem_ring Ch l))

theorem norm_coord_le_one (l : Ch.CoordinateIndex) : ‖Ch.coord l‖ ≤ 1 := norm_le_one_of_mem_ring Ch (coord_mem_ring Ch l)

noncomputable def coordInValuationRing (l : Ch.CoordinateIndex) : (adjoinValuation K u).integer := toValuationRing (Ch.coord l) (coord_mem_sup_adjoin Ch u l) (norm_coord_le_one Ch l)

noncomputable def complementCoordInValuationRing : (adjoinValuation K u).integer :=
  toValuationRing Ch.x0 (le_sup_adjoin_simple u (ring_subset Ch Ch.x0_mem.1)) (norm_le_one_of_mem_ring Ch Ch.x0_mem.1)

noncomputable def optionCoord (o : Option Ch.CoordinateIndex) : AbsorbingWords.RealHahnSeriesField κ := o.elim Ch.x0 Ch.coord

theorem range_optionCoord : Set.range (optionCoord Ch) = insert Ch.x0 (Set.range Ch.coord) := by
  ext x; constructor
  · rintro ⟨_ | l, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨l, rfl⟩]
  · rintro (rfl | ⟨l, rfl⟩)
    exacts [⟨none, rfl⟩, ⟨some l, rfl⟩]

noncomputable def coordEvalHom : CoordPolyRing Ch →+* (adjoinValuation K u).integer := eval₂Hom (unitBallToValuationRing u) fun o => o.elim (complementCoordInValuationRing Ch u) (coordInValuationRing Ch u)

theorem valuationRingToField_comp_coordEvalHom : (valuationRingToField u).comp (coordEvalHom Ch u) = (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp only [coordEvalHom, RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, valuationRingToField_unitBallToValuationRing]
    exact (MvPolynomial.aeval_C (optionCoord Ch) c).symm
  · rcases l with _ | l <;> simp [coordEvalHom, coordInValuationRing, complementCoordInValuationRing, toValuationRing, valuationRingToField_apply, optionCoord]

variable {u} in
noncomputable def shiftedCoord (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) (l : Ch.CoordinateIndex) :
    ParamPolyRing K u :=
  C (coordInValuationRing Ch u l) + if l = Sum.inr (Sum.inl j) then C (toValuationRing (e * u) he he') * X 0 else 0

variable {u} in
noncomputable def shiftedCoordEvalHom (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) :
    CoordPolyRing Ch →+* ParamPolyRing K u :=
  eval₂Hom ((C : (adjoinValuation K u).integer →+* ParamPolyRing K u).comp (unitBallToValuationRing u)) fun o => o.elim (C (complementCoordInValuationRing Ch u)) (shiftedCoord Ch j e he he')

theorem mk_comp_shiftedCoordEvalHom (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    (Ideal.Quotient.mk (maxIdealExtension K u)).comp (shiftedCoordEvalHom Ch j e he he'.le) =
      (Ideal.Quotient.mk (maxIdealExtension K u)).comp ((C : (adjoinValuation K u).integer →+* ParamPolyRing K u).comp (coordEvalHom Ch u)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp [shiftedCoordEvalHom, coordEvalHom]
  · rcases l with _ | l
    · simp [shiftedCoordEvalHom, coordEvalHom]
    simp only [shiftedCoordEvalHom, coordEvalHom, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', shiftedCoord, Option.elim_some]
    rw [RingHom.map_add]
    split_ifs
    · have : (C (toValuationRing (e * u) he he'.le) * X 0 : ParamPolyRing K u) ∈ maxIdealExtension K u :=
        Ideal.mul_mem_right _ _ (C_mem_maxIdealExtension_of_norm_lt_one u _ he')
      rw [Ideal.Quotient.eq_zero_iff_mem.2 this, add_zero]
    · rw [map_zero, add_zero]

theorem ringHom_eval_eq_eval_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (q : Polynomial R) (y : R) :
    g (q.eval y) = (q.map g).eval (g y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem mk_eval_map_shiftedCoordEvalHom (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1)
    (p : Polynomial (CoordPolyRing Ch)) (y : (adjoinValuation K u).integer) :
    Ideal.Quotient.mk (maxIdealExtension K u) ((p.map (shiftedCoordEvalHom Ch j e he he'.le)).eval (C y)) =
      Ideal.Quotient.mk (maxIdealExtension K u) (C ((p.map (coordEvalHom Ch u)).eval y)) := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, mk_comp_shiftedCoordEvalHom Ch j u e he he']
  have := ringHom_eval_eq_eval_map ((Ideal.Quotient.mk (maxIdealExtension K u)).comp (C : (adjoinValuation K u).integer →+* ParamPolyRing K u))
    (p.map (coordEvalHom Ch u)) y
  rw [Polynomial.map_map] at this
  exact this.symm

section
variable {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)} (hstd : Ch.IsStandardEtalePresentation θ G)
include hstd

theorem exists_lift_coordPolyRing : ∃ Gm : Polynomial (CoordPolyRing Ch),
    Gm.map (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom = G := by
  have h : G ∈ Polynomial.lifts (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn : G.coeff n ∈ Algebra.adjoin (hahnGroundValuationRing k κ) (Set.range (optionCoord Ch)) := by
      rw [range_optionCoord]; exact hstd.2.1 n
    rw [Algebra.adjoin_range_eq_range_aeval] at hn
    exact hn
  exact h

noncomputable def liftedPoly : Polynomial (CoordPolyRing Ch) := (exists_lift_coordPolyRing Ch hstd).choose

theorem liftedPoly_map : (liftedPoly Ch hstd).map (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom = G :=
  (exists_lift_coordPolyRing Ch hstd).choose_spec

theorem theta_mem_ring : θ ∈ Ch.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints.theta_mem_ring hstd

theorem theta_mem_sup_adjoin : θ ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch (theta_mem_ring Ch hstd))

theorem norm_theta_le_one : ‖θ‖ ≤ 1 := norm_le_one_of_mem_ring Ch (theta_mem_ring Ch hstd)

noncomputable def thetaInValuationRing : (adjoinValuation K u).integer := toValuationRing θ (theta_mem_sup_adjoin Ch u hstd) (norm_theta_le_one Ch hstd)

theorem valuationRingToField_eval_map_coordEvalHom (p : Polynomial (CoordPolyRing Ch)) :
    valuationRingToField u ((p.map (coordEvalHom Ch u)).eval (thetaInValuationRing Ch u hstd)) =
      (p.map (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom).eval θ := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, valuationRingToField_comp_coordEvalHom]
  rfl

theorem eval_map_coordEvalHom_liftedPoly_eq_zero : ((liftedPoly Ch hstd).map (coordEvalHom Ch u)).eval (thetaInValuationRing Ch u hstd) = 0 := by
  apply valuationRingToField_injective u
  rw [valuationRingToField_eval_map_coordEvalHom Ch u hstd, map_zero, liftedPoly_map]
  exact hstd.2.2.2.1

theorem norm_derivative_liftedPoly_eval_eq_one :
    ‖valuationRingToField u (((Polynomial.derivative (liftedPoly Ch hstd)).map (coordEvalHom Ch u)).eval (thetaInValuationRing Ch u hstd))‖ = 1 := by
  rw [valuationRingToField_eval_map_coordEvalHom Ch u hstd, ← Polynomial.derivative_map, liftedPoly_map]
  have := hstd.2.2.2.2.1
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  simpa [normValuation_apply] using this

theorem eval_map_shiftedCoordEvalHom_mem_maxIdealExtension (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    ((liftedPoly Ch hstd).map (shiftedCoordEvalHom Ch j e he he'.le)).eval (C (thetaInValuationRing Ch u hstd)) ∈ maxIdealExtension K u := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eval_map_shiftedCoordEvalHom Ch j u e he he', eval_map_coordEvalHom_liftedPoly_eq_zero Ch u hstd,
    map_zero, map_zero]

theorem exists_mul_derivative_eval_sub_one_mem_maxIdealExtension (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    ∃ c : ParamPolyRing K u, c * (Polynomial.derivative ((liftedPoly Ch hstd).map (shiftedCoordEvalHom Ch j e he he'.le))).eval
      (C (thetaInValuationRing Ch u hstd)) - 1 ∈ maxIdealExtension K u := by
  have hd : IsUnit (((Polynomial.derivative (liftedPoly Ch hstd)).map (coordEvalHom Ch u)).eval (thetaInValuationRing Ch u hstd)) := by
    rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
    have h1 := norm_derivative_liftedPoly_eval_eq_one Ch u hstd
    have h2 : ((adjoinValuation K u (((Polynomial.derivative (liftedPoly Ch hstd)).map (coordEvalHom Ch u)).eval (thetaInValuationRing Ch u hstd)).1 :
        ℝ≥0) : ℝ) = 1 := by rw [adjoinValuation_apply]; exact h1
    exact_mod_cast h2
  obtain ⟨du, hdu⟩ := hd
  refine ⟨C (↑du⁻¹ : (adjoinValuation K u).integer), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, map_mul, Polynomial.derivative_map,
    mk_eval_map_shiftedCoordEvalHom Ch j u e he he', ← map_mul, ← map_mul, ← hdu, Units.inv_mul, map_one, map_one,
    sub_self]

noncomputable def shiftedRootHenselSystem (e : AbsorbingWords.RealHahnSeriesField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    HenselSystem (ParamPolyRing K u) (maxIdealExtension K u) :=
  henselSystemOfPolynomial ((liftedPoly Ch hstd).map (shiftedCoordEvalHom Ch j e he he'.le)) (C (thetaInValuationRing Ch u hstd)) (eval_map_shiftedCoordEvalHom_mem_maxIdealExtension Ch j u hstd e he he')
    (exists_mul_derivative_eval_sub_one_mem_maxIdealExtension Ch j u hstd e he he')

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
