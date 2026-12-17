import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtensionAlgHom
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {z' : L}

theorem norm_eq_one_of_isGaussPoint {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hGa.1 i
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem radiusHypotheses_of_isTranslationAutomorphism {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a} (hGa : IsGaussPoint (normValuation Ω) L.val a 1)
    (hax : IsTranslationAutomorphism A z' j Φ) (hfix : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) : RadiusHypotheses A z' where
  invariant_at_radius := hfix
  nt := hnt
  nul f hf := by
    have h := (hax.1 f hf).summable.tendsto_atTop_zero
    have h2 := h.norm
    rw [norm_zero] at h2
    refine h2.congr fun e => ?_
    rw [norm_mul, norm_pow, norm_mul, norm_eq_one_of_isGaussPoint hGa j, mul_one]

variable [CompleteSpace Ω]

theorem eq_specializeAt_of_isConjugateAction (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a}
    (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ) (a' : Fin N → Ω) (Q Q' : L →ₐ[k] Ω)
    (hQ : PreservesValuation (normValuation Ω) Q) (hM : Φ.IsConjugateAction true a' Q Q') : Q' = specializeAt H Q ![a' j] := by
  obtain ⟨J, hJ, hJQ, hJa, hQ'⟩ := hM
  have ha' : ‖(![a' j] : Fin 1 → Ω) 0‖ ≤ 1 := by
    rw [Matrix.cons_val_zero, ← hJa j, hJ, norm_eq_one_of_isGaussPoint hGa j]
  rw [specializeAt_eq_extensionAlgHom H hQ ha']
  have hcont : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have key : ∀ p : L, MemFlowSubalgebra A p → Q' p = series A Q (Q z' * (![a' j] : Fin 1 → Ω) 0) p := by
    intro p hp
    have hs := (hax.1 p hp).map J hcont
    rw [hQ' p, if_pos rfl, ← hs.tsum_eq]
    unfold series
    congr 1; funext e
    simp only [Function.comp, seriesTerm, map_mul, map_pow, coeff_eq_coeff_toPowerSeries, hJQ, hJa, Matrix.cons_val_zero]
  ext f
  obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
  have e1 : Q' f = Q' (reprNum A f) / Q' (reprDen A f) := by rw [← map_div₀, ← hf]
  have e2 : extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') f = extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprNum A f) /
      extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [e1, e2, key _ hp, key _ hq, extensionAlgHom_eq_series_of_memCenter H Q hQ _ _ hp, extensionAlgHom_eq_series_of_memCenter H Q hQ _ _ hq]

theorem isTrivialOnGraded_of_isTranslationAutomorphism (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a}
    (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ) : Φ.IsTrivialOnGraded := by
  intro f hf hf0
  have hM : Φ.IsConjugateAction true a L.val ((Φ.g : Ω →ₐ[k] Ω).comp L.val) :=
    ⟨AlgEquiv.refl, fun z => rfl, fun f => rfl, fun i => rfl, fun f => by simp⟩
  have hOv : PreservesValuation (normValuation Ω) L.val := fun f => rfl
  have e := eq_specializeAt_of_isConjugateAction H hGa hax a L.val _ hOv hM
  have hs : ‖(![a j] : Fin 1 → Ω) 0‖ ≤ 1 := by rw [Matrix.cons_val_zero, norm_eq_one_of_isGaussPoint hGa j]
  have := norm_extensionAlgHom_sub_lt H L.val hOv _ (norm_apply_mul_le_norm hOv hs) (f := ⟨f, hf⟩) (fun h => hf0 (congrArg Subtype.val h))
  rw [← specializeAt_eq_extensionAlgHom H hOv hs, ← e] at this
  simpa using this

theorem hasSum_specializeAt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (specializeAt H P s f) := by
  rw [specializeAt_eq_extensionAlgHom H hP (hs 0), extensionAlgHom_eq_series_of_memCenter H P hP _ _ hf]
  exact (summable_of_tendsto_zero (termsTendstoZero_of_mem_axisRing H hP (norm_apply_mul_le_norm hP (hs 0)) hf)).hasSum

theorem norm_specializeAt_sub_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : f ≠ 0) : ‖specializeAt H P s f - P f‖ < ‖P f‖ := by
  rw [specializeAt_eq_extensionAlgHom H hP (hs 0)]
  exact norm_extensionAlgHom_sub_lt H P hP _ _ hf

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
