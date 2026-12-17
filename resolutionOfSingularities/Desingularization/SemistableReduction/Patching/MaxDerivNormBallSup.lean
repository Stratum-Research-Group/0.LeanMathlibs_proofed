import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.AttainedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem isPoint_of_mem_normalizedBlowup (L : LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) :
    BirationalAlgebra.IsPoint R := by
  obtain ⟨⟨S, -, -, hch, e⟩, -⟩ := (L.resolutionHypotheses_of_logRegularChartProperties.nv K j F F.X s F.var F.inv hs.1 hs.2.1).1
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA⟩

theorem exists_taylor_isLogTranslation (L : LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s)
    (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R)) :
    ∃ τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) ∧
      IsLogTranslation c 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ, h0, hT, hR'⟩ := (L.taylorPt K (Desingularization.LogRegularModels.pullback F.X F.π) R (isPoint_of_mem_normalizedBlowup L hs hR) c).1 1
  exact ⟨τ, h0, hT, hR' (one_mem _)⟩

theorem mem_and_toFun_le_idealNorm_of_mem_pullback (H : Hypotheses k) {R₀ R : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (C : IsUniqueCenterInTube F w R₀) {s J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hcn : IsCenterOnNormalizedBlowup F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, f ∈ R ∧ w.v f ≤ Desingularization.LogRegularModels.idealNorm F.X J w := by
  obtain ⟨-, p, m⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_isCenterInBlowup hcn)]
  exact toFun_le_of_mem_span hcn.2 (fun x hx => C.le_of_isCenterInBlowup hcn (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)) p.le m

theorem exists_mem_pullback_toFun_eq_idealNorm (H : Hypotheses k) {R₀ R : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (C : IsUniqueCenterInTube F w R₀) {s J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hcn : IsCenterOnNormalizedBlowup F s w R) (hJ : F.IsAdmissibleIdeal F.X J) : ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, w.v f = Desingularization.LogRegularModels.idealNorm F.X J w := by
  obtain ⟨⟨f, hf, e⟩, -, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  rw [C.pullback_eq_span hcn.2 (C.le_of_isCenterInBlowup hcn)]
  exact ⟨f, Submodule.subset_span hf, e⟩

theorem modelBoundsTaylorNorm_iff (L : LocalAlgebraInputs k) (T : TaylorMapComputesDerivNormAndBallSup k) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w ∈ F.tube F.X) : ModelBoundsTaylorNorm F s J w ↔ IsLogRegularAtCenterOnBlowup F s w ∧ ballSup F s J 1 w ≤ Desingularization.LogRegularModels.idealNorm F.X J w := by
  constructor
  · rintro ⟨R, hR, hc, c, τ, h0, hT, hP⟩
    have hcn : IsCenterOnNormalizedBlowup F s w R := ⟨hR, hc⟩
    refine ⟨⟨R, hcn, ⟨c⟩⟩, ?_⟩
    obtain ⟨hb, f, hf, d, e⟩ := (T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl
    rw [← e, one_pow, mul_one]
    refine le_trans ?_ (hP f hf)
    show _ ≤ ⨆ d, w.v (coeff d (τ f))
    refine le_ciSup (f := fun d => w.v (coeff d (τ f))) ⟨ballSup F s J 1 w, ?_⟩ d
    rintro _ ⟨d', rfl⟩
    have := hb f hf d'
    rwa [one_pow, mul_one] at this
  · rintro ⟨⟨R, hcn, ⟨c⟩⟩, hle⟩
    obtain ⟨τ, h0, hT, -⟩ := exists_taylor_isLogTranslation L hs hcn.1 c
    refine ⟨R, hcn.1, hcn.2, c, τ, h0, hT, fun f hf => ?_⟩
    show (⨆ d, w.v (coeff d (τ f))) ≤ _
    refine (ciSup_le fun d => ?_).trans hle
    have := ((T K j F s J hs hJ w hw R hcn c τ h0 hT).2 1 zero_le_one le_rfl).1 f hf d
    rwa [one_pow, mul_one] at this

theorem maxDerivNorm_ballSup_of_isGoodAtCenter (L : LocalAlgebraInputs k) (T : TaylorMapComputesDerivNormAndBallSup k) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) :
    maxDerivNorm F s J 0 w = Desingularization.LogRegularModels.idealNorm F.X J w ∧ 0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ Monotone (fun n => maxDerivNorm F s J n w) ∧
    (∀ n, maxDerivNorm F s J n w ≤ ballSup F s J 1 w) ∧ ballSup F s J 1 w ≤ 1 ∧ ballSup F s J 0 w = Desingularization.LogRegularModels.idealNorm F.X J w ∧
    (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm F s J n w * r ^ n ≤ ballSup F s J r w) ∧ ∃ n, maxDerivNorm F s J n w * r ^ n = ballSup F s J r w) ∧
    (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → ballSup F s J r w ≤ ballSup F s J r' w) ∧
    (∀ t, (∀ r, 0 ≤ r → r < 1 → ballSup F s J r w ≤ t) → ballSup F s J 1 w ≤ t) := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  obtain ⟨R, hcn, ⟨c⟩⟩ := hg
  obtain ⟨τ, h0, hT, hco⟩ := exists_taylor_isLogTranslation L hs hcn.1 c
  have TT := T K j F s J hs hJ w hw R hcn c τ h0 hT
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := monotone_and_sup_of_attained_bounds (Desingularization.LogRegularModels.pullback F.X J R) (fun f d => w.v (coeff d (τ f)))
    (fun f d => w.nonneg _) (fun n => maxDerivNorm F s J n w) (fun r => ballSup F s J r w) TT.1 TT.2
  have hP := mem_and_toFun_le_idealNorm_of_mem_pullback L.resolutionHypotheses_of_logRegularChartProperties C hcn hJ
  obtain ⟨f₀, hf₀, e₀⟩ := exists_mem_pullback_toFun_eq_idealNorm L.resolutionHypotheses_of_logRegularChartProperties C hcn hJ
  have D0 : maxDerivNorm F s J 0 w = Desingularization.LogRegularModels.idealNorm F.X J w := by
    obtain ⟨f, hf, d, hd, e⟩ := (TT.1 0).2
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.1 hd)
    subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, h0] at e
    refine le_antisymm ?_ ?_
    · rw [← e]; exact (hP f hf).2
    · have := (TT.1 0).1 f₀ hf₀ 0 (by simp)
      rwa [coeff_zero_eq_constantCoeff_apply, h0, e₀] at this
  refine ⟨D0, (C.exists_eq_idealNorm_and_pos_and_le L.resolutionHypotheses_of_logRegularChartProperties hJ).2.1, m1, m2, ?_, m3.trans D0, m4, m5, m6⟩
  obtain ⟨f, hf, d, e⟩ := (TT.2 1 zero_le_one le_rfl).2
  rw [← e, one_pow, mul_one]
  exact (hcn.2.2 _ (hco f (hP f hf).1 d)).1

end Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties
