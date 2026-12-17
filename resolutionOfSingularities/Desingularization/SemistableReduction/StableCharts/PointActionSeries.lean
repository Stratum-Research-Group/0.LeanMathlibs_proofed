import Desingularization.SemistableReduction.StableCharts.PointAction
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L}

theorem norm_eq_one_of_isGaussTuple {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hGa.1 i
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem radiusHypotheses_of_not_isTight {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricFamily L a} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (hax : IsFormalFlowFamily A z' j Φ) (hfix : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊) (hnt : ¬ A.IsTight ‖(z' : Ω)‖₊) : RadiusHypotheses A z' where
  invariant_at_norm := hfix
  nt := hnt
  nul f hf := by
    have h := (hax.1 f hf).summable.tendsto_atTop_zero
    have h2 := h.norm
    rw [norm_zero] at h2
    refine h2.congr fun e => ?_
    rw [norm_mul, norm_pow, norm_mul, norm_eq_one_of_isGaussTuple hGa j, mul_one]

variable [CompleteSpace Ω]

theorem eq_pointAction_of_moves (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricFamily L a}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hax : IsFormalFlowFamily A z' j Φ) (a' : Fin N → Ω) (Q Q' : L →ₐ[k] Ω)
    (hQ : IsOverValuation (normValuation Ω) Q) (hM : Φ.Moves true a' Q Q') : Q' = pointAction H Q ![a' j] := by
  obtain ⟨J, hJ, hJQ, hJa, hQ'⟩ := hM
  have ha' : ‖(![a' j] : Fin 1 → Ω) 0‖ ≤ 1 := by
    rw [Matrix.cons_val_zero, ← hJa j, hJ, norm_eq_one_of_isGaussTuple hGa j]
  rw [pointAction_eq_seriesAlgHom H hQ ha']
  have hcont : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have key : ∀ p : L, MemCoordinateRing A p → Q' p = termSeries A Q (Q z' * (![a' j] : Fin 1 → Ω) 0) p := by
    intro p hp
    have hs := (hax.1 p hp).map J hcont
    rw [hQ' p, if_pos rfl, ← hs.tsum_eq]
    unfold termSeries
    congr 1; funext e
    simp only [Function.comp, seriesTerm, map_mul, map_pow, coeff_eq_coeff_toPowerSeries, hJQ, hJa, Matrix.cons_val_zero]
  ext f
  obtain ⟨hp, hq, hq0, hf⟩ := memCoordinateRing_repr_and_eq_div A f
  have e1 : Q' f = Q' (reprNumerator A f) / Q' (reprDenominator A f) := by rw [← map_div₀, ← hf]
  have e2 : seriesAlgHom H Q hQ _ (norm_map_mul_le hQ ha') f = seriesAlgHom H Q hQ _ (norm_map_mul_le hQ ha') (reprNumerator A f) /
      seriesAlgHom H Q hQ _ (norm_map_mul_le hQ ha') (reprDenominator A f) := by rw [← map_div₀, ← hf]
  rw [e1, e2, key _ hp, key _ hq, seriesAlgHom_eq_termSeries H Q hQ _ _ hp, seriesAlgHom_eq_termSeries H Q hQ _ _ hq]

theorem isGradedTrivial_of_isFormalFlowFamily (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricFamily L a}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hax : IsFormalFlowFamily A z' j Φ) : Φ.IsGradedTrivial := by
  intro f hf hf0
  have hM : Φ.Moves true a L.val ((Φ.g : Ω →ₐ[k] Ω).comp L.val) :=
    ⟨AlgEquiv.refl, fun z => rfl, fun f => rfl, fun i => rfl, fun f => by simp⟩
  have hOv : IsOverValuation (normValuation Ω) L.val := fun f => rfl
  have e := eq_pointAction_of_moves H hGa hax a L.val _ hOv hM
  have hs : ‖(![a j] : Fin 1 → Ω) 0‖ ≤ 1 := by rw [Matrix.cons_val_zero, norm_eq_one_of_isGaussTuple hGa j]
  have := norm_seriesAlgHom_sub_lt H L.val hOv _ (norm_map_mul_le hOv hs) (f := ⟨f, hf⟩) (fun h => hf0 (congrArg Subtype.val h))
  rw [← pointAction_eq_seriesAlgHom H hOv hs, ← e] at this
  simpa using this

theorem hasSum_pointAction (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (pointAction H P s f) := by
  rw [pointAction_eq_seriesAlgHom H hP (hs 0), seriesAlgHom_eq_termSeries H P hP _ _ hf]
  exact (summable_of_tendsto_zero (termsTendstoZero_of_mem_localSubalgebra H hP (norm_map_mul_le hP (hs 0)) hf)).hasSum

theorem norm_pointAction_sub_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : f ≠ 0) : ‖pointAction H P s f - P f‖ < ‖P f‖ := by
  rw [pointAction_eq_seriesAlgHom H hP (hs 0)]
  exact norm_seriesAlgHom_sub_lt H P hP _ _ hf

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows
