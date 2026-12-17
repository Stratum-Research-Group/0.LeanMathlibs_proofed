import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ActsThroughHenselianFunction
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {e : AbsorbingWords.RealHahnSeriesField κ}

noncomputable def coordInAdjoin (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (u : AbsorbingWords.RealHahnSeriesField κ) (l : Ch.CoordinateIndex) :
    (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) := ⟨Ch.coord l, coord_mem_sup_adjoin Ch u l⟩

noncomputable def optionCoordInAdjoin (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (u : AbsorbingWords.RealHahnSeriesField κ) (o : Option Ch.CoordinateIndex) :
    (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) := o.elim ⟨Ch.x0, complementCoord_mem_sup_adjoin⟩ (coordInAdjoin Ch u)

theorem val_comp_aeval_optionCoordInAdjoin :
    ((K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val.toRingHom).comp
      (aeval (optionCoordInAdjoin Ch u) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] _).toRingHom =
      (aeval (optionCoord Ch) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] AbsorbingWords.RealHahnSeriesField κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · change ((aeval (optionCoordInAdjoin Ch u) (C c) : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) : AbsorbingWords.RealHahnSeriesField κ) = aeval (optionCoord Ch) (C c)
    rw [aeval_C, aeval_C]
    rfl
  · rcases l with _ | l <;> simp [optionCoordInAdjoin, coordInAdjoin, optionCoord]

variable {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)}

theorem eval_liftedPoly_optionCoordInAdjoin_theta_eq_zero (hstd : Ch.IsStandardEtalePresentation θ G) :
    ((liftedPoly Ch hstd).map (aeval (optionCoordInAdjoin Ch u) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] _).toRingHom).eval
      (⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) = 0 := by
  apply Subtype.val_injective
  have := ringHom_eval_eq_eval_map ((K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val.toRingHom)
    ((liftedPoly Ch hstd).map (aeval (optionCoordInAdjoin Ch u) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] _).toRingHom)
    (⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)))
  rw [Polynomial.map_map, val_comp_aeval_optionCoordInAdjoin, liftedPoly_map] at this
  refine this.trans ?_
  simpa using hstd.2.2.2.1

theorem startingAction_theta (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1) (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u))
    (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ)
    (hP : IsIsometricPoint (adjoinValuation K u) P) (hs : ‖s 0‖ ≤ 1) :
    startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ =
      henselRootOfPoint (F := AbsorbingWords.RealHahnSeriesField κ) (shiftedRootHenselSystem Ch j u hstd e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he)) ⟨0, Nat.zero_lt_one⟩
        (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  have hs' : ‖e * s 0‖ ≤ 1 := norm_e_mul_le_one H he hs
  set Q := startingAction (C := Ch) (j := j) (r := r) P (e * s 0) with hQ
  have hAdm : IsAdmissiblePoint (maxIdealExtension K u) (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) :=
    HenselSolutions.isAdmissiblePoint_evalPoint (adjoinValuation K u) (adjoinValuation K u).integer le_rfl (restrictPoint P (adjoinValuation K u).integer) (fun x => hP x.1) s
      (fun i => by rw [Subsingleton.elim i 0]; exact hs)
  have hcomp : (evalPoint (restrictPoint P (adjoinValuation K u).integer) s).comp (shiftedCoordEvalHom Ch j e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he).le) =
      (Q : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →+* AbsorbingWords.RealHahnSeriesField κ).comp
        (aeval (optionCoordInAdjoin Ch u) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] _).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedCoordEvalHom, eval₂Hom_C, evalPoint_C]
      change P (algebraMap k _ (c : k)) = Q (aeval (optionCoordInAdjoin Ch u) (C c))
      rw [aeval_C]
      change _ = Q (algebraMap k _ (c : k))
      rw [AlgHom.commutes, AlgHom.commutes]
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedCoordEvalHom, eval₂Hom_X']
      rcases l with _ | l
      · change evalPoint (restrictPoint P (adjoinValuation K u).integer) s (C (complementCoordInValuationRing Ch u)) = Q (aeval (optionCoordInAdjoin Ch u) (X none))
        rw [evalPoint_C, aeval_X]
        exact (startingAction_complementCoord H he hP hs).symm
      · change evalPoint (restrictPoint P (adjoinValuation K u).integer) s (shiftedCoord Ch j e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he).le l) =
          Q (aeval (optionCoordInAdjoin Ch u) (X (some l)))
        rw [← startingAction_coord H he l hP hs, aeval_X]
        rfl
  unfold shiftedRootHenselSystem
  symm
  refine henselRootOfPoint_eq hS _ hAdm _ ?_ ?_
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    have := ringHom_eval_eq_eval_map (Q : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →+* AbsorbingWords.RealHahnSeriesField κ)
      ((liftedPoly Ch hstd).map (aeval (optionCoordInAdjoin Ch u) : CoordPolyRing Ch →ₐ[hahnGroundValuationRing k κ] _).toRingHom) ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩
    rw [eval_liftedPoly_optionCoordInAdjoin_theta_eq_zero hstd, map_zero] at this
    exact this.symm
  · rw [evalPoint_C]
    have := (isStartingAction_startingAction H hP hs').1.1.1 ⟨θ, ring_subset Ch (theta_mem_ring Ch hstd)⟩ (theta_mem_ring Ch hstd)
    exact this

theorem ActsThroughHenselianFunction.theta (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1) (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u)) : ActsThroughHenselianFunction Ch j r u e θ :=
  ⟨theta_mem_sup_adjoin Ch u hstd, norm_theta_le_one Ch hstd,
    henselRootOfPoint (F := AbsorbingWords.RealHahnSeriesField κ) (shiftedRootHenselSystem Ch j u hstd e (e_mul_u_mem_sup_adjoin H he) (norm_e_mul_u_lt_one H he)) ⟨0, Nat.zero_lt_one⟩,
    isHenselianFunctionWithResidue_henselRootOfPoint hS, fun P s hP hs => startingAction_theta H he hstd hS P s hP hs⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
