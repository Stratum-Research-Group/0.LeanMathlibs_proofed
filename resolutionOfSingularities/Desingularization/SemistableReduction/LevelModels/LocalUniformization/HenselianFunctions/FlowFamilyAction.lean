import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedAlgHomAction
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L}

theorem norm_eq_one_of_isGaussTuple {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hGa.1 i
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem radiusHypotheses_of_isFlowFamily {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : ParameterFamily L a} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (hax : IsFlowFamily A z' j Φ) (hfix : A.IsContractiveOnDisc ‖(z' : Ω)‖₊) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) : RadiusHypotheses A z' where
  invariant_at_radius := hfix
  nt := hnt
  nul f hf := by
    have h := (hax.1 f hf).summable.tendsto_atTop_zero
    have h2 := h.norm
    rw [norm_zero] at h2
    refine h2.congr fun e => ?_
    rw [norm_mul, norm_pow, norm_mul, norm_eq_one_of_isGaussTuple hGa j, mul_one]

variable [CompleteSpace Ω]

theorem eq_axisAction_of_isTranslate (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : ParameterFamily L a}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hax : IsFlowFamily A z' j Φ) (a' : Fin N → Ω) (Q Q' : L →ₐ[k] Ω)
    (hQ : PreservesValuation (normValuation Ω) Q) (hM : Φ.IsTranslate true a' Q Q') : Q' = axisAction H Q ![a' j] := by
  obtain ⟨J, hJ, hJQ, hJa, hQ'⟩ := hM
  have ha' : ‖(![a' j] : Fin 1 → Ω) 0‖ ≤ 1 := by
    rw [Matrix.cons_val_zero, ← hJa j, hJ, norm_eq_one_of_isGaussTuple hGa j]
  rw [axisAction_eq_extendAlgHom H hQ ha']
  have hcont : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have key : ∀ p : L, MemSubalgebra A p → Q' p = seriesSum A Q (Q z' * (![a' j] : Fin 1 → Ω) 0) p := by
    intro p hp
    have hs := (hax.1 p hp).map J hcont
    rw [hQ' p, if_pos rfl, ← hs.tsum_eq]
    unfold seriesSum
    congr 1; funext e
    simp only [Function.comp, seriesTerm, map_mul, map_pow, coeff_eq_coeff_toPowerSeries, hJQ, hJa, Matrix.cons_val_zero]
  ext f
  obtain ⟨hp, hq, hq0, hf⟩ := reprNum_reprDen_spec A f
  have e1 : Q' f = Q' (reprNum A f) / Q' (reprDen A f) := by rw [← map_div₀, ← hf]
  have e2 : extendAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') f = extendAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprNum A f) /
      extendAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [e1, e2, key _ hp, key _ hq, extendAlgHom_eq_seriesSum_of_memSubalgebra H Q hQ _ _ hp, extendAlgHom_eq_seriesSum_of_memSubalgebra H Q hQ _ _ hq]

theorem actsTriviallyOnGraded_of_isFlowFamily (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : ParameterFamily L a}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hax : IsFlowFamily A z' j Φ) : Φ.ActsTriviallyOnGraded := by
  intro f hf hf0
  have hM : Φ.IsTranslate true a L.val ((Φ.g : Ω →ₐ[k] Ω).comp L.val) :=
    ⟨AlgEquiv.refl, fun z => rfl, fun f => rfl, fun i => rfl, fun f => by simp⟩
  have hOv : PreservesValuation (normValuation Ω) L.val := fun f => rfl
  have e := eq_axisAction_of_isTranslate H hGa hax a L.val _ hOv hM
  have hs : ‖(![a j] : Fin 1 → Ω) 0‖ ≤ 1 := by rw [Matrix.cons_val_zero, norm_eq_one_of_isGaussTuple hGa j]
  have := norm_extendAlgHom_sub_lt H L.val hOv _ (norm_apply_mul_le_norm hOv hs) (f := ⟨f, hf⟩) (fun h => hf0 (congrArg Subtype.val h))
  rw [← axisAction_eq_extendAlgHom H hOv hs, ← e] at this
  simpa using this

theorem hasSum_axisAction (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (axisAction H P s f) := by
  rw [axisAction_eq_extendAlgHom H hP (hs 0), extendAlgHom_eq_seriesSum_of_memSubalgebra H P hP _ _ hf]
  exact (summable_of_tendsto_zero (termsTendstoZero_of_mem_axisRing H hP (norm_apply_mul_le_norm hP (hs 0)) hf)).hasSum

theorem norm_axisAction_sub_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : f ≠ 0) : ‖axisAction H P s f - P f‖ < ‖P f‖ := by
  rw [axisAction_eq_extendAlgHom H hP (hs 0)]
  exact norm_extendAlgHom_sub_lt H P hP _ _ hf

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
