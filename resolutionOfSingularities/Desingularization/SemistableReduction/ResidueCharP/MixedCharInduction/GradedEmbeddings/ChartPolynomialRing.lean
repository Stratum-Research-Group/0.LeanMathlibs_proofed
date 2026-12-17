import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnGroundValuationRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing C_mem_maxIdealExtension_of_norm_lt_one liftedPoly liftedPoly_map maxIdealExtension CoordPolyRing hahnGroundValuationRing norm_algebraMap_hahnGroundValuationRing_le_one ring_subset norm_le_one_of_mem_ring valuationRingToField valuationRingToField_eval_map_coordEvalHom valuationRingToField_injective valuationRingToField_comp_coordEvalHom norm_derivative_liftedPoly_eval_eq_one exists_lift_coordPolyRing le_sup_adjoin_simple unitBallToValuationRing mem_integer_iff mk_eval_map_shiftedCoordEvalHom mk_comp_shiftedCoordEvalHom shiftedCoordEvalHom shiftedRootHenselSystem eval_map_shiftedCoordEvalHom_mem_maxIdealExtension exists_mul_derivative_eval_sub_one_mem_maxIdealExtension range_optionCoord coordEvalHom eval_map_coordEvalHom_liftedPoly_eq_zero shiftedCoord optionCoord coordInValuationRing coord_mem_ring thetaInValuationRing theta_mem_sup_adjoin norm_theta_le_one theta_mem_ring coord_mem_sup_adjoin norm_coord_le_one toValuationRing adjoinValuation adjoinValuation_apply complementCoordInValuationRing
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin Ch.c) (u : OfResidueField κ)

noncomputable abbrev adjoinValuation (K : IntermediateField k (OfResidueField κ)) (u : OfResidueField κ) :
    Valuation (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) ℝ≥0 := restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)

theorem mem_adjoinValuation_integer_iff {x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))} :
    x ∈ (adjoinValuation K u).integer ↔ ‖(x : OfResidueField κ)‖ ≤ 1 := by
  change restrictValuation (normValuation (OfResidueField κ)) _ x ≤ 1 ↔ _
  rw [restrictValuation, Valuation.comap_apply, normValuation_apply, ← NNReal.coe_le_coe]
  simp

theorem adjoinValuation_apply (x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) :
    ((adjoinValuation K u x : ℝ≥0) : ℝ) = ‖(x : OfResidueField κ)‖ := by
  change ((restrictValuation (normValuation (OfResidueField κ)) _ x : ℝ≥0) : ℝ) = _
  rw [restrictValuation, Valuation.comap_apply, normValuation_apply]
  simp

variable {u} in
noncomputable def toValuationRing (x : OfResidueField κ) (hx : x ∈ K ⊔ k⟮u⟯) (hv : ‖x‖ ≤ 1) : (adjoinValuation K u).integer :=
  ⟨⟨x, hx⟩, (mem_adjoinValuation_integer_iff u).2 hv⟩

abbrev ValuationRingPoly (K : IntermediateField k (OfResidueField κ)) (u : OfResidueField κ) := MvPolynomial (Fin 1) (adjoinValuation K u).integer

noncomputable abbrev maximalExtendedIdeal (K : IntermediateField k (OfResidueField κ)) (u : OfResidueField κ) : Ideal (ValuationRingPoly K u) :=
  extendedMaximalIdeal (adjoinValuation K u) (adjoinValuation K u).integer 1

theorem C_mem_of_norm_lt_one (x : (adjoinValuation K u).integer) (hx : ‖x.1.1‖ < 1) :
    (C x : ValuationRingPoly K u) ∈ maximalExtendedIdeal K u := by
  refine Ideal.subset_span ⟨x, ?_, rfl⟩
  rw [← NNReal.coe_lt_coe, adjoinValuation_apply]
  simpa using hx

noncomputable def valuationRingCoe : (adjoinValuation K u).integer →+* OfResidueField κ :=
  ((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →+* OfResidueField κ).comp
    (adjoinValuation K u).integer.subtype

theorem valuationIntegerCoe_apply (x : (adjoinValuation K u).integer) : valuationRingCoe u x = x.1.1 := rfl

theorem valuationIntegerCoe_injective : Function.Injective (valuationRingCoe (K := K) u) := fun x y h =>
  Subtype.ext (Subtype.ext h)

noncomputable abbrev hahnIntegers (k κ : Type u) [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] : Subring k :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))

theorem norm_algebraMap_le_one (c : hahnIntegers k κ) : ‖algebraMap k (OfResidueField κ) c‖ ≤ 1 := by
  have h : normValuation (OfResidueField κ) (algebraMap k (OfResidueField κ) c) ≤ 1 := c.2
  rw [normValuation_apply] at h
  exact_mod_cast h

abbrev ChartPolynomialRing : Type u := MvPolynomial (Option Ch.CoordinateIndex) (hahnIntegers k κ)

noncomputable def integersToValuationRing : hahnIntegers k κ →+* (adjoinValuation K u).integer :=
  ((algebraMap k (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))).comp (hahnIntegers k κ).subtype).codRestrict (adjoinValuation K u).integer
    fun c => (mem_adjoinValuation_integer_iff u).2 (norm_algebraMap_le_one c)

theorem valuationIntegerCoe_algebraMap (c : hahnIntegers k κ) : valuationRingCoe (K := K) u (integersToValuationRing u c) = algebraMap k (OfResidueField κ) c := rfl

theorem coord_mem_sup_adjoin (l : Ch.CoordinateIndex) : Ch.coord l ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch (t_mem_ring Ch l))

theorem norm_coord_le_one (l : Ch.CoordinateIndex) : ‖Ch.coord l‖ ≤ 1 := norm_le_one_of_mem_ring Ch (t_mem_ring Ch l)

noncomputable def coordinateInValuationRing (l : Ch.CoordinateIndex) : (adjoinValuation K u).integer := toValuationRing (Ch.coord l) (coord_mem_sup_adjoin Ch u l) (norm_coord_le_one Ch l)

noncomputable def baseCoordinateInValuationRing : (adjoinValuation K u).integer :=
  toValuationRing Ch.x0 (le_sup_adjoin_simple u (ring_subset Ch Ch.x0_mem.1)) (norm_le_one_of_mem_ring Ch Ch.x0_mem.1)

noncomputable def chartCoordinate (o : Option Ch.CoordinateIndex) : OfResidueField κ := o.elim Ch.x0 Ch.coord

theorem range_chartCoordinate : Set.range (chartCoordinate Ch) = insert Ch.x0 (Set.range Ch.coord) := by
  ext x; constructor
  · rintro ⟨_ | l, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨l, rfl⟩]
  · rintro (rfl | ⟨l, rfl⟩)
    exacts [⟨none, rfl⟩, ⟨some l, rfl⟩]

noncomputable def coordinateHom : ChartPolynomialRing Ch →+* (adjoinValuation K u).integer := eval₂Hom (integersToValuationRing u) fun o => o.elim (baseCoordinateInValuationRing Ch u) (coordinateInValuationRing Ch u)

theorem valuationRingCoe_comp_coordinateHom : (valuationRingCoe u).comp (coordinateHom Ch u) = (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp only [coordinateHom, RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, valuationIntegerCoe_algebraMap]
    exact (MvPolynomial.aeval_C (chartCoordinate Ch) c).symm
  · rcases l with _ | l <;> simp [coordinateHom, coordinateInValuationRing, baseCoordinateInValuationRing, toValuationRing, valuationIntegerCoe_apply, chartCoordinate]

variable {u} in
noncomputable def shiftedCoordinate (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) (l : Ch.CoordinateIndex) :
    ValuationRingPoly K u :=
  C (coordinateInValuationRing Ch u l) + if l = Sum.inr (Sum.inl j) then C (toValuationRing (e * u) he he') * X 0 else 0

variable {u} in
noncomputable def shiftedEvalHom (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ ≤ 1) :
    ChartPolynomialRing Ch →+* ValuationRingPoly K u :=
  eval₂Hom ((C : (adjoinValuation K u).integer →+* ValuationRingPoly K u).comp (integersToValuationRing u)) fun o => o.elim (C (baseCoordinateInValuationRing Ch u)) (shiftedCoordinate Ch j e he he')

theorem mk_comp_shiftedEvalHom (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    (Ideal.Quotient.mk (maximalExtendedIdeal K u)).comp (shiftedEvalHom Ch j e he he'.le) =
      (Ideal.Quotient.mk (maximalExtendedIdeal K u)).comp ((C : (adjoinValuation K u).integer →+* ValuationRingPoly K u).comp (coordinateHom Ch u)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp [shiftedEvalHom, coordinateHom]
  · rcases l with _ | l
    · simp [shiftedEvalHom, coordinateHom]
    simp only [shiftedEvalHom, coordinateHom, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', shiftedCoordinate, Option.elim_some]
    rw [RingHom.map_add]
    split_ifs
    · have : (C (toValuationRing (e * u) he he'.le) * X 0 : ValuationRingPoly K u) ∈ maximalExtendedIdeal K u :=
        Ideal.mul_mem_right _ _ (C_mem_of_norm_lt_one u _ he')
      rw [Ideal.Quotient.eq_zero_iff_mem.2 this, add_zero]
    · rw [map_zero, add_zero]

theorem mk_eval_map_shiftedEvalHom (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1)
    (p : Polynomial (ChartPolynomialRing Ch)) (y : (adjoinValuation K u).integer) :
    Ideal.Quotient.mk (maximalExtendedIdeal K u) ((p.map (shiftedEvalHom Ch j e he he'.le)).eval (C y)) =
      Ideal.Quotient.mk (maximalExtendedIdeal K u) (C ((p.map (coordinateHom Ch u)).eval y)) := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, mk_comp_shiftedEvalHom Ch j u e he he']
  have := ringHom_eval_eq_eval_map ((Ideal.Quotient.mk (maximalExtendedIdeal K u)).comp (C : (adjoinValuation K u).integer →+* ValuationRingPoly K u))
    (p.map (coordinateHom Ch u)) y
  rw [Polynomial.map_map] at this
  exact this.symm

section
variable {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)} (hstd : Ch.IsStandardEtalePresentation θ G)
include hstd

theorem exists_map_aeval_chartCoordinate_eq : ∃ Gm : Polynomial (ChartPolynomialRing Ch),
    Gm.map (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom = G := by
  have h : G ∈ Polynomial.lifts (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn : G.coeff n ∈ Algebra.adjoin (hahnIntegers k κ) (Set.range (chartCoordinate Ch)) := by
      rw [range_chartCoordinate]; exact hstd.2.1 n
    rw [Algebra.adjoin_range_eq_range_aeval] at hn
    exact hn
  exact h

noncomputable def liftedPolynomial : Polynomial (ChartPolynomialRing Ch) := (exists_map_aeval_chartCoordinate_eq Ch hstd).choose

theorem map_aeval_eq : (liftedPolynomial Ch hstd).map (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom = G :=
  (exists_map_aeval_chartCoordinate_eq Ch hstd).choose_spec

theorem theta_mem_ring : θ ∈ Ch.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints.theta_mem_ring hstd

theorem theta_mem_sup_adjoin : θ ∈ K ⊔ k⟮u⟯ := le_sup_adjoin_simple u (ring_subset Ch (theta_mem_ring Ch hstd))

theorem norm_theta_le_one : ‖θ‖ ≤ 1 := norm_le_one_of_mem_ring Ch (theta_mem_ring Ch hstd)

noncomputable def thetaInValuationRing : (adjoinValuation K u).integer := toValuationRing θ (theta_mem_sup_adjoin Ch u hstd) (norm_theta_le_one Ch hstd)

theorem valuationIntegerCoe_eval_map (p : Polynomial (ChartPolynomialRing Ch)) :
    valuationRingCoe u ((p.map (coordinateHom Ch u)).eval (thetaInValuationRing Ch u hstd)) =
      (p.map (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom).eval θ := by
  rw [ringHom_eval_eq_eval_map, Polynomial.map_map, valuationRingCoe_comp_coordinateHom]
  rfl

theorem liftedPolynomial_map_coordinateHom_eval_eq_zero : ((liftedPolynomial Ch hstd).map (coordinateHom Ch u)).eval (thetaInValuationRing Ch u hstd) = 0 := by
  apply valuationIntegerCoe_injective u
  rw [valuationIntegerCoe_eval_map Ch u hstd, map_zero, map_aeval_eq]
  exact hstd.2.2.2.1

theorem norm_derivative_liftedPolynomial_eval_eq_one :
    ‖valuationRingCoe u (((Polynomial.derivative (liftedPolynomial Ch hstd)).map (coordinateHom Ch u)).eval (thetaInValuationRing Ch u hstd))‖ = 1 := by
  rw [valuationIntegerCoe_eval_map Ch u hstd, ← Polynomial.derivative_map, map_aeval_eq]
  have := hstd.2.2.2.2.1
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  simpa [normValuation_apply] using this

theorem liftedPolynomial_map_shiftedEvalHom_eval_mem (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    ((liftedPolynomial Ch hstd).map (shiftedEvalHom Ch j e he he'.le)).eval (C (thetaInValuationRing Ch u hstd)) ∈ maximalExtendedIdeal K u := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eval_map_shiftedEvalHom Ch j u e he he', liftedPolynomial_map_coordinateHom_eval_eq_zero Ch u hstd,
    map_zero, map_zero]

theorem exists_mul_derivative_eval_sub_one_mem (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    ∃ c : ValuationRingPoly K u, c * (Polynomial.derivative ((liftedPolynomial Ch hstd).map (shiftedEvalHom Ch j e he he'.le))).eval
      (C (thetaInValuationRing Ch u hstd)) - 1 ∈ maximalExtendedIdeal K u := by
  have hd : IsUnit (((Polynomial.derivative (liftedPolynomial Ch hstd)).map (coordinateHom Ch u)).eval (thetaInValuationRing Ch u hstd)) := by
    rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
    have h1 := norm_derivative_liftedPolynomial_eval_eq_one Ch u hstd
    have h2 : ((adjoinValuation K u (((Polynomial.derivative (liftedPolynomial Ch hstd)).map (coordinateHom Ch u)).eval (thetaInValuationRing Ch u hstd)).1 :
        ℝ≥0) : ℝ) = 1 := by rw [adjoinValuation_apply]; exact h1
    exact_mod_cast h2
  obtain ⟨du, hdu⟩ := hd
  refine ⟨C (↑du⁻¹ : (adjoinValuation K u).integer), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, map_mul, Polynomial.derivative_map,
    mk_eval_map_shiftedEvalHom Ch j u e he he', ← map_mul, ← map_mul, ← hdu, Units.inv_mul, map_one, map_one,
    sub_self]

noncomputable def shiftedRootPresentation (e : OfResidueField κ) (he : e * u ∈ K ⊔ k⟮u⟯) (he' : ‖e * u‖ < 1) :
    HenselSystem (ValuationRingPoly K u) (maximalExtendedIdeal K u) :=
  henselSystemOfPolynomial ((liftedPolynomial Ch hstd).map (shiftedEvalHom Ch j e he he'.le)) (C (thetaInValuationRing Ch u hstd)) (liftedPolynomial_map_shiftedEvalHom_eval_mem Ch j u hstd e he he')
    (exists_mul_derivative_eval_sub_one_mem Ch j u hstd e he he')

end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
