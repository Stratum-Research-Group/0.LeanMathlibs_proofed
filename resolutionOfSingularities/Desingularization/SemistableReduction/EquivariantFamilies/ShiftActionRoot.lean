import Desingularization.SemistableReduction.EquivariantFamilies.HenselianFunctionAction
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {e : Desingularization.AbsorbingWords.RealHahnSeries κ}

noncomputable def coordinatesInAdjoin (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (u : Desingularization.AbsorbingWords.RealHahnSeries κ) (l : Ch.CoordinateIndex) :
    (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) := ⟨Ch.coordinates l, coordinates_mem_sup_adjoin Ch u l⟩

theorem val_comp_aeval_coordinatesInAdjoin :
    ((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val.toRingHom).comp
      (aeval (coordinatesInAdjoin Ch u) : MvPolynomial Ch.CoordinateIndex k →ₐ[k] _).toRingHom =
      (aeval Ch.coordinates : MvPolynomial Ch.CoordinateIndex k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · simp
  · simp [coordinatesInAdjoin]

variable {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)}

theorem eval_map_coordinatesInAdjoin_root_eq_zero (hstd : Ch.IsStandardEtale θ G) :
    (G.map (aeval (coordinatesInAdjoin Ch u) : MvPolynomial Ch.CoordinateIndex k →ₐ[k] _).toRingHom).eval
      (⟨θ, root_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) = 0 := by
  apply Subtype.val_injective
  have := ringHom_eval_eq_eval_map ((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val.toRingHom)
    (G.map (aeval (coordinatesInAdjoin Ch u) : MvPolynomial Ch.CoordinateIndex k →ₐ[k] _).toRingHom)
    (⟨θ, root_mem_sup_adjoin Ch u hstd⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)))
  rw [Polynomial.map_map, val_comp_aeval_coordinatesInAdjoin] at this
  refine this.trans ?_
  simpa using hstd.2.2.1

theorem shiftAction_root (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u))
    (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hP : IsPointOverValuation (valuationAdjoin K u) P) (hs : ‖s 0‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨θ, root_mem_sup_adjoin Ch u hstd⟩ =
      rootOfPoint (F := Desingularization.AbsorbingWords.RealHahnSeries κ) (shiftedRootPresentation Ch j u htriv hstd e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he)) ⟨0, Nat.zero_lt_one⟩
        (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s) := by
  have hs' : ‖e * s 0‖ ≤ 1 := norm_mul_le_one_of_norm_le_one H he hs
  set Q := shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) with hQ
  have hAdm : Desingularization.HenselianFunctions.IsAdmissible (maxIdealPolynomial K u) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s) :=
    Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (valuationAdjoin K u) (valuationAdjoin K u).integer le_rfl (restrictPoint P (valuationAdjoin K u).integer) (fun x => hP x.1) s
      (fun i => by rw [Subsingleton.elim i 0]; exact hs)
  have hcomp : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s).comp (shiftedCoordinateEval Ch j htriv e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he).le) =
      (Q : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp
        (aeval (coordinatesInAdjoin Ch u) : MvPolynomial Ch.CoordinateIndex k →ₐ[k] _).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedCoordinateEval, eval₂Hom_C, evalPoint_restrictPoint_C]
      simp [algebraMapToInteger]
    · simp only [RingHom.coe_comp, Function.comp_apply, shiftedCoordinateEval, eval₂Hom_X']
      rw [← shiftAction_coordinates H he l hP hs]
      simp [coordinatesInAdjoin, hQ]
  unfold shiftedRootPresentation
  symm
  refine rootOfPoint_eq hS _ hAdm _ ?_ ?_
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    have := ringHom_eval_eq_eval_map (Q : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →+* Desingularization.AbsorbingWords.RealHahnSeries κ)
      (G.map (aeval (coordinatesInAdjoin Ch u) : MvPolynomial Ch.CoordinateIndex k →ₐ[k] _).toRingHom) ⟨θ, root_mem_sup_adjoin Ch u hstd⟩
    rw [eval_map_coordinatesInAdjoin_root_eq_zero hstd, map_zero] at this
    exact this.symm
  · rw [evalPoint_restrictPoint_C]
    exact (isShiftFixingGenerator_shiftAction_and_sameGraded H hP hs').1.1.1 ⟨θ, localRing_le_toSubalgebra Ch (root_mem_localRing Ch hstd)⟩ (root_mem_localRing Ch hstd)

theorem ActsThroughHenselianFunction.root (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖Algebra.algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u)) : ActsThroughHenselianFunction Ch j r u e θ :=
  ⟨root_mem_sup_adjoin Ch u hstd, norm_root_le_one Ch hstd,
    rootOfPoint (F := Desingularization.AbsorbingWords.RealHahnSeries κ) (shiftedRootPresentation Ch j u htriv hstd e (mul_mem_sup_adjoin H he) (norm_mul_lt_one H he)) ⟨0, Nat.zero_lt_one⟩,
    isHenselianFunctionWithResidue_rootOfPoint hS, fun P s hP hs => shiftAction_root H he htriv hstd hS P s hP hs⟩

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
