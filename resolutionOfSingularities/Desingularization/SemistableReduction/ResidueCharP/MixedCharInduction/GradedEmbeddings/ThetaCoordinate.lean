import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing liftedPoly liftedPoly_map ActsThroughHenselianFunction ActsThroughHenselianFunction.theta StandingHypotheses maxIdealExtension CoordPolyRing hahnGroundValuationRing ring_subset startingAction isStartingAction_startingAction startingAction_coord startingAction_theta startingAction_complementCoord e_mul_u_mem_sup_adjoin norm_e_mul_u_lt_one norm_e_mul_le_one shiftedCoordEvalHom shiftedRootHenselSystem evalPoint_C eval_liftedPoly_optionCoordInAdjoin_theta_eq_zero shiftedCoord coordInAdjoin optionCoordInAdjoin optionCoord theta_mem_sup_adjoin norm_theta_le_one theta_mem_ring coord_mem_sup_adjoin adjoinValuation val_comp_aeval_optionCoordInAdjoin complementCoordInValuationRing complementCoord_mem_sup_adjoin
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {e : OfResidueField κ}

noncomputable def coordinateInAdjoin (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (u : OfResidueField κ) (l : Ch.CoordinateIndex) :
    (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) := ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩

noncomputable def chartCoordinateInAdjoin (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (u : OfResidueField κ) (o : Option Ch.CoordinateIndex) :
    (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) := o.elim ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ (coordinateInAdjoin Ch u)

theorem val_comp_aeval_chartCoordinateInAdjoin :
    ((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val.toRingHom).comp
      (aeval (chartCoordinateInAdjoin Ch u) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] _).toRingHom =
      (aeval (chartCoordinate Ch) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] OfResidueField κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · change ((aeval (chartCoordinateInAdjoin Ch u) (C c) : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) : OfResidueField κ) = aeval (chartCoordinate Ch) (C c)
    rw [aeval_C, aeval_C]
    rfl
  · rcases l with _ | l <;> simp [chartCoordinateInAdjoin, coordinateInAdjoin, chartCoordinate]

variable {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)}

theorem liftedPolynomial_map_chartCoordinateInAdjoin_eval_theta (hstd : Ch.IsStandardEtalePresentation θ G) :
    ((liftedPolynomial Ch hstd).map (aeval (chartCoordinateInAdjoin Ch u) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] _).toRingHom).eval
      (⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) = 0 := by
  apply Subtype.val_injective
  have := ringHom_eval_eq_eval_map ((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val.toRingHom)
    ((liftedPolynomial Ch hstd).map (aeval (chartCoordinateInAdjoin Ch u) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] _).toRingHom)
    (⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)))
  rw [Polynomial.map_map, val_comp_aeval_chartCoordinateInAdjoin, map_aeval_eq] at this
  refine this.trans ?_
  simpa using hstd.2.2.2.1

theorem shiftAction_theta (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1) (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u))
    (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ)
    (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ =
      henselRootOfPoint (F := OfResidueField κ) (shiftedRootPresentation Ch j u hstd e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he)) ⟨0, Nat.zero_lt_one⟩
        (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  have hs' : ‖e * s 0‖ ≤ 1 := norm_mul_le_one H he hs
  set Q := shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) with hQ
  have hAdm : IsAdmissiblePoint (maximalExtendedIdeal K u) (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) :=
    HenselSolutions.isAdmissiblePoint_evalPoint (adjoinValuation K u) (adjoinValuation K u).integer le_rfl (restrictPoint P (adjoinValuation K u).integer) (fun x => hP x.1) s
      (fun i => by rw [Subsingleton.elim i 0]; exact hs)
  have hcomp : (evalPoint (restrictPoint P (adjoinValuation K u).integer) s).comp (shiftedEvalHom Ch j e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he).le) =
      (Q : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →+* OfResidueField κ).comp
        (aeval (chartCoordinateInAdjoin Ch u) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] _).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedEvalHom, eval₂Hom_C, evalPoint_C]
      change P (Algebra.algebraMap k _ (c : k)) = Q (aeval (chartCoordinateInAdjoin Ch u) (C c))
      rw [aeval_C]
      change _ = Q (Algebra.algebraMap k _ (c : k))
      rw [AlgHom.commutes, AlgHom.commutes]
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedEvalHom, eval₂Hom_X']
      rcases l with _ | l
      · change evalPoint (restrictPoint P (adjoinValuation K u).integer) s (C (baseCoordinateInValuationRing Ch u)) = Q (aeval (chartCoordinateInAdjoin Ch u) (X none))
        rw [evalPoint_C, aeval_X]
        exact (shiftAction_complementCoord H he hP hs).symm
      · change evalPoint (restrictPoint P (adjoinValuation K u).integer) s (shiftedCoordinate Ch j e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he).le l) =
          Q (aeval (chartCoordinateInAdjoin Ch u) (X (some l)))
        rw [← shiftAction_coord H he l hP hs, aeval_X]
        rfl
  unfold shiftedRootPresentation
  symm
  refine henselRootOfPoint_eq hS _ hAdm _ ?_ ?_
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    have := ringHom_eval_eq_eval_map (Q : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →+* OfResidueField κ)
      ((liftedPolynomial Ch hstd).map (aeval (chartCoordinateInAdjoin Ch u) : ChartPolynomialRing Ch →ₐ[hahnIntegers k κ] _).toRingHom) ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩
    rw [liftedPolynomial_map_chartCoordinateInAdjoin_eval_theta hstd, map_zero] at this
    exact this.symm
  · rw [evalPoint_C]
    exact (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP hs').1.1.1 ⟨θ, ring_subset Ch (theta_mem_ring Ch hstd)⟩ (theta_mem_ring Ch hstd)

theorem ActsHenselianly.theta (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1) (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u)) : ActsHenselianly Ch j r u e θ :=
  ⟨theta_mem_sup_adjoin Ch u hstd, norm_theta_le_one Ch hstd,
    henselRootOfPoint (F := OfResidueField κ) (shiftedRootPresentation Ch j u hstd e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he)) ⟨0, Nat.zero_lt_one⟩,
    isHenselianFunctionWithResidue_henselRootOfPoint hS, fun P s hP hs => shiftAction_theta H he hstd hS P s hP hs⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
