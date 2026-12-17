import Desingularization.SemistableReduction.Patching.MaxDerivNormMulIdeal
import Desingularization.FunctorialResolution.BlockChains.Patching.MaxDerivNormBallSup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.maxDerivNorm_ballSup_mulIdeal_of_blockChain (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (T : TaylorMapComputesDerivNormAndBallSup k) {s J g : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) (hπ : IsPrincipalUniformizer F)
    (hgq : F.IsAdmissibleIdeal F.X g) (hpr : IsPrincipalAtCenterOnBlowup F s g w) :
    (∀ n, maxDerivNorm F s (mulIdeal J g) n w = maxDerivNorm F s J n w * Desingularization.LogRegularModels.idealNorm F.X g w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s (mulIdeal J g) r w = ballSup F s J r w * Desingularization.LogRegularModels.idealNorm F.X g w := by
  obtain ⟨R₀, Cx⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  obtain ⟨R, hcn, ⟨c⟩⟩ := hg
  obtain ⟨τ, h0, hT, hco⟩ := _root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.exists_taylor_isLogTranslation_of_blockChain L hs hcn.1 c
  have hJg : F.IsAdmissibleIdeal F.X (mulIdeal J g) :=
    (L.model.qops (L.resolutionHypotheses_of_logRegularChartProperties.sm K j F) (isOpenSubspace_of_subset F.inv subset_rfl) hJ hgq).1
  have TJ := T K j F s J hs hJ w hw R hcn c τ h0 hT
  have TG := T K j F s (mulIdeal J g) hs hJg w hw R hcn c τ h0 hT
  have le := Cx.le_of_isCenterInBlowup hcn
  obtain ⟨R', hcn', g0, hg0⟩ := hpr
  rw [(_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup L.resolutionHypotheses_of_logRegularChartProperties hw hs).unique hcn' hcn, Cx.pullback_eq_span hcn.2 le] at hg0
  have prS : IsPrincipalSubmodule R (Submodule.span R (g R₀)) := ⟨g0, SetLike.coe_injective hg0⟩
  obtain ⟨m, hmR, hvm, hspan⟩ := Cx.exists_generator_toFun_eq_idealNorm_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hgq hcn.2 le prS
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := (Cx.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hgq).2.1
    rw [← hvm, toFun_zero hcn.2] at this
    exact lt_irrefl _ this
  obtain ⟨Tm, hTm, eT⟩ := Cx.isMonomialSubmodule_of_isPrincipalSubmodule hπ hgq hcn.2 le prS
  have hB := (L.resolutionHypotheses_of_logRegularChartProperties.ms K j F (Desingularization.LogRegularModels.normalizedBlowup F.X s) R Tm ⟨s, hs, rfl⟩ hcn.1 ⟨c⟩ hTm).1
    (Desingularization.LogRegularModels.spanIn R {x | ∃ f ∈ Desingularization.LogRegularModels.spanIn R Tm, ∃ d, x = coeff d (τ f)}) ⟨c, τ, h0, hT, rfl⟩
  have hsp : Submodule.span R {m} = Submodule.span R Tm := by rw [← hspan, eT]
  have hmT : m ∈ Desingularization.LogRegularModels.spanIn R Tm := by
    show m ∈ Submodule.span R Tm
    rw [← hsp]; exact Submodule.mem_span_singleton_self m
  have hu : ∀ d, ∃ a : R, a • m = coeff d (τ m) := fun d => by
    have h1 : coeff d (τ m) ∈ Desingularization.LogRegularModels.spanIn R {x | ∃ f ∈ Desingularization.LogRegularModels.spanIn R Tm, ∃ d, x = coeff d (τ f)} :=
      Submodule.subset_span ⟨m, hmT, d, rfl⟩
    rw [hB] at h1
    have h2 : coeff d (τ m) ∈ Submodule.span R {m} := by rw [hsp]; exact h1
    exact Submodule.mem_span_singleton.1 h2
  choose a ha using hu
  let U : MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K := fun d => (a d : K)
  have hUc : ∀ d, coeff d U = a d := fun d => rfl
  have hτm : τ m = C m * U := by
    ext d
    rw [coeff_C_mul, hUc, ← ha d, Subalgebra.smul_def, smul_eq_mul, mul_comm]
  have hU0 : constantCoeff U = 1 := by
    have := h0 m
    rw [hτm, map_mul, constantCoeff_C] at this
    exact mul_left_cancel₀ hm0 (this.trans (mul_one m).symm)
  have hUR : HasCoeffsIn (R : Set K) U := fun d => by rw [hUc]; exact (a d).2
  obtain ⟨hUi, hUU⟩ := FC.seriesExpansion_exists.coefIn_inv hUR
    (by rw [hU0]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩)
  have hpJ : Desingularization.LogRegularModels.pullback F.X J R = (Submodule.span R (J R₀) : Set K) := Cx.pullback_eq_span hcn.2 le J
  have hpG : ∀ h, h ∈ Desingularization.LogRegularModels.pullback F.X (mulIdeal J g) R ↔ ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, f * m = h := by
    intro h
    rw [Cx.pullback_eq_span hcn.2 le (mulIdeal J g), span_mulIdeal le, hspan, hpJ]
    exact Submodule.mem_mul_span_singleton
  have hmul : ∀ f, τ (f * m) = C m * (τ f * U) := fun f => by rw [map_mul, hτm]; ring
  have hdiv : ∀ f, τ (f * m) * U⁻¹ = C m * τ f := fun f => by
    rw [hmul]
    calc C m * (τ f * U) * U⁻¹ = C m * τ f * (U * U⁻¹) := by ring
      _ = C m * τ f := by rw [hUU, mul_one]
  have hPR := _root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.mem_and_toFun_le_idealNorm_of_mem_pullback_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties Cx hcn hJ
  have hmem : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, f * m ∈ Desingularization.LogRegularModels.pullback F.X (mulIdeal J g) R :=
    fun f hf => (hpG _).2 ⟨f, hf, rfl⟩
  have hM : Desingularization.LogRegularModels.idealNorm F.X g w = w.v m := hvm.symm
  refine ⟨fun n => le_antisymm ?_ ?_, fun r hr0 hr1 => le_antisymm ?_ ?_⟩
  · obtain ⟨h, hh, d, hd, e⟩ := (TG.1 n).2
    obtain ⟨f, hf, rfl⟩ := (hpG h).1 hh
    have D0 : 0 ≤ maxDerivNorm F s J n w := by
      obtain ⟨f', -, d', -, e'⟩ := (TJ.1 n).2; rw [← e']; exact w.nonneg _
    obtain ⟨x1, x2⟩ := coeff_mul_mem_and_mul_pow_le hcn.2 (hco f (hPR f hf).1) hUR zero_le_one le_rfl D0 d
      fun d₁ d₂ h12 => by
        rw [one_pow, mul_one]; exact (TJ.1 n).1 f hf d₁ ((degree_le_of_add_eq h12).trans hd)
    rw [one_pow, mul_one] at x2
    rw [← e, hmul, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 x1), hM,
      mul_comm (maxDerivNorm F s J n w)]
    exact mul_le_mul_of_nonneg_left x2 (w.nonneg m)
  · obtain ⟨f, hf, d, hd, e⟩ := (TJ.1 n).2
    have D0 : 0 ≤ maxDerivNorm F s (mulIdeal J g) n w := by
      obtain ⟨f', -, d', -, e'⟩ := (TG.1 n).2; rw [← e']; exact w.nonneg _
    obtain ⟨-, x2⟩ := coeff_mul_mem_and_mul_pow_le hcn.2 (hco (f * m) (mul_mem (hPR f hf).1 hmR)) hUi
      zero_le_one le_rfl D0 d
      fun d₁ d₂ h12 => by
        rw [one_pow, mul_one]
        exact (TG.1 n).1 (f * m) (hmem f hf) d₁ ((degree_le_of_add_eq h12).trans hd)
    rw [one_pow, mul_one, hdiv, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _
      (hcn.2.1 (hco f (hPR f hf).1 d))] at x2
    rw [← e, hM, mul_comm]; exact x2
  · obtain ⟨h, hh, d, e⟩ := (TG.2 r hr0 hr1).2
    obtain ⟨f, hf, rfl⟩ := (hpG h).1 hh
    have B0 : 0 ≤ ballSup F s J r w := by
      obtain ⟨f', -, d', e'⟩ := (TJ.2 r hr0 hr1).2
      rw [← e']; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
    obtain ⟨x1, x2⟩ := coeff_mul_mem_and_mul_pow_le hcn.2 (hco f (hPR f hf).1) hUR hr0 hr1 B0 d
      fun d₁ d₂ _ => (TJ.2 r hr0 hr1).1 f hf d₁
    rw [← e, hmul, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 x1), hM]
    calc w.v m * w.v (coeff d (τ f * U)) * r ^ Finsupp.degree d
        = w.v m * (w.v (coeff d (τ f * U)) * r ^ Finsupp.degree d) := by ring
      _ ≤ w.v m * ballSup F s J r w := mul_le_mul_of_nonneg_left x2 (w.nonneg m)
      _ = ballSup F s J r w * w.v m := mul_comm _ _
  · obtain ⟨f, hf, d, e⟩ := (TJ.2 r hr0 hr1).2
    have B0 : 0 ≤ ballSup F s (mulIdeal J g) r w := by
      obtain ⟨f', -, d', e'⟩ := (TG.2 r hr0 hr1).2
      rw [← e']; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
    obtain ⟨-, x2⟩ := coeff_mul_mem_and_mul_pow_le hcn.2 (hco (f * m) (mul_mem (hPR f hf).1 hmR)) hUi
      hr0 hr1 B0 d
      fun d₁ d₂ _ => (TG.2 r hr0 hr1).1 (f * m) (hmem f hf) d₁
    rw [hdiv, coeff_C_mul, w.mul _ (hcn.2.1 hmR) _ (hcn.2.1 (hco f (hPR f hf).1 d))] at x2
    rw [← e, hM]
    calc w.v (coeff d (τ f)) * r ^ Finsupp.degree d * w.v m
        = w.v m * w.v (coeff d (τ f)) * r ^ Finsupp.degree d := by ring
      _ ≤ _ := x2

end Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties
