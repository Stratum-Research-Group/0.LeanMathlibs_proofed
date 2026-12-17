import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.SemistableReduction.Patching.GlueIdealsAcrossOverlap
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem hasLogTaylorExpansion_congr {K : Type u} [Field K] [Algebra k K] {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasLogTaylorExpansion π R P ↔ HasLogTaylorExpansion π' R P := by
  unfold HasLogTaylorExpansion; rw [h]

theorem powIdeal_zero {K : Type u} [Field K] [Algebra k K] (I : Desingularization.LogRegularModels.IdealSheaf k K) : powIdeal I 0 = fun (R : Subalgebra k K) => (R : Set K) := by
  funext R
  ext x
  simp only [powIdeal, pow_zero, Submodule.one_eq_range, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem modelBoundsTaylorNorm_iff_of_isFrameLocalization (L : LocalAlgebraInputs k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsFrameLocalization A.F F' A.c c' s) {w : A.Point} (hw : w ∈ F'.tube F'.X) {I I' : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hc : ∀ R, IsCenterOnNormalizedBlowup F' I' w R ↔ IsCenterOnNormalizedBlowup A.F I w R) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) :
    ModelBoundsTaylorNorm F' I' (Desingularization.LogRegularModels.pullback A.space J) w ↔ A.ModelBoundsTaylorNorm I J w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  have key : ∀ R, IsCenterOnNormalizedBlowup F' I' w R → (HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F'.X F'.π) R (fun _ τ => ∀ f ∈ Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback A.space J) R,
      Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f) ≤ Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space J) w) ↔
      HasLogTaylorExpansion A.uniformizerIdeal R (fun _ τ => ∀ f ∈ Desingularization.LogRegularModels.pullback A.space J R, Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f) ≤ A.idealNorm J w)) := by
    intro R hR
    obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hR.1
    obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc hR.2) ⟨z, hz, hd⟩
    rw [e2 J, ((h6 J hJ).2.2 w hw).1]
    exact hasLogTaylorExpansion_congr e1 _
  constructor
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((hc R).1 ⟨h1, h2⟩).1, h2, (key R ⟨h1, h2⟩).1 h3⟩
  · rintro ⟨R, h1, h2, h3⟩
    have hh := (hc R).2 ⟨h1, h2⟩
    exact ⟨R, hh.1, h2, (key R hh).2 h3⟩

theorem isModelCenter_iff_of_isModelCenter (C : NormCalculus k) {K : Type u} [Field K] [Algebra k K] {j j' : ℕ} {F₁ : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F₂ : Desingularization.LogRegularModels.TorusInvariantPair k K j'}
    {s₁ s₂ : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (h₁ : F₁.IsAdmissibleIdeal F₁.X s₁) (hw₁ : w ∈ F₁.tube F₁.X)
    (h₂ : F₂.IsAdmissibleIdeal F₂.X s₂) (hw₂ : w ∈ F₂.tube F₂.X) (c₁ : IsCenterOnNormalizedBlowup F₁ s₁ w R) (c₂ : IsCenterOnNormalizedBlowup F₂ s₂ w R) :
    ∀ R', IsCenterOnNormalizedBlowup F₁ s₁ w R' ↔ IsCenterOnNormalizedBlowup F₂ s₂ w R' := fun R' =>
  ⟨fun h => (C.cn.ex h₁ hw₁).unique c₁ h ▸ c₂, fun h => (C.cn.ex h₂ hw₂).unique c₂ h ▸ c₁⟩

theorem isPrincipalAt_pullback_of_mem_normalizedBlowup (L : LocalAlgebraInputs k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s) R :=
  (L.normalizedBlowupChartDescription.var A.F.var hs.1).2.2.1 R hR

theorem exists_isModelCenter_isLogRegular_isPrincipalAt (L : LocalAlgebraInputs k) (C : NormCalculus k) {A : LocalizedFrame k} {I₀ E e s₁ : Desingularization.LogRegularModels.IdealSheaf k A.K} (h₀ : A.IsStable I₀) (hE : A.IsStable E)
    (he : A.IsStable e) (h₁ : A.IsStable s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm I₀ (mulIdeal E e) w → IsPrincipalAtCenterOnBlowup A.F s₁ (mulIdeal E e) w) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (sE : A.ModelBoundsTaylorNorm I₀ E w) (se : A.ModelBoundsTaylorNorm I₀ e w) :
    ∃ R, IsCenterOnNormalizedBlowup A.F (mulIdeal s₁ e) w R ∧ IsCenterOnNormalizedBlowup A.F s₁ w R ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space E) R ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space e) R ∧ A.BoundsMutually I₀ s₁ w := by
  have st := (C.see.st A).2.2
  have h₂ := (st s₁ e h₁ he).1
  have hg : A.ModelBoundsTaylorNorm I₀ (mulIdeal E e) w := ((C.see.ops A I₀ E e h₀.1 hE.1 he.1 w hw).1).2 ⟨sE, se⟩
  obtain ⟨R₁, c₁, p₁⟩ := hst w hw hg
  obtain ⟨pE, pe⟩ := (C.cn.pr_mul h₁.1 hE.1 he.1 c₁.1).1 p₁
  have ps₁ := isPrincipalAt_pullback_of_mem_normalizedBlowup L h₁.1 c₁.1
  have ps₂ : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) R₁ := (C.cn.pr_mul h₁.1 h₁.1 he.1 c₁.1).2 ⟨ps₁, pe⟩
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw
  have q₂ := isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1
  have q₁ : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s₁) R₂ := ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 q₂).1
  have d₁ : Desingularization.LogRegularModels.Dominates R₂ R₁ := (C.cn.dom h₁.1 h₂.1 hw c₁ c₂).2 q₁
  have d₂ : Desingularization.LogRegularModels.Dominates R₁ R₂ := (C.cn.dom h₂.1 h₁.1 hw c₂ c₁).2 ps₂
  obtain rfl : R₁ = R₂ := le_antisymm d₁.1 d₂.1
  obtain ⟨R₀, c₀, g₀⟩ := ((C.see.ops A I₀ E E h₀.1 hE.1 hE.1 w hw).2.2.2.2.1) sE
  have lb := ((hr w hw R₀ R₁ c₀ c₁).2 g₀)
  obtain ⟨g₁, eq, -⟩ := C.lb.good A.pp h₀.1 h₁.1 hw c₀ c₁ g₀ lb
  exact ⟨R₁, c₂, c₁, g₁, pE, pe, eq⟩

theorem idealNorm_powMulPowUniformizer (L : LocalAlgebraInputs k) {A : LocalizedFrame k} {a : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : Desingularization.LogRegularModels.IsCoherentIdeal A.space a) {w : A.Point} (hw : w ∈ A.F.link) (N U : ℕ) :
    A.idealNorm (powMulPowUniformizer A.F a N U) w = A.idealNorm a w ^ N * Real.exp (-1) ^ U := by
  have ce := hw.1.2.2
  have o := L.idls.ops ha A.F.idl
  have o' := L.idls.ops A.F.idl A.F.idl
  rw [LocalizedFrame.idealNorm, powMulPowUniformizer, (L.valuation_point.norm_ops A.F.var (o.2.2.1 N) (o'.2.2.1 U) ce).1,
    (L.valuation_point.norm_ops A.F.var ha ha ce).2.2.1 N, (L.valuation_point.norm_ops A.F.var A.F.idl A.F.idl ce).2.2.1 U, hw.2]

theorem pow_mul_exp_neg_one_pow_lt_of_le_mul {X₁ α β : ℝ} {N U U' : ℕ} (hb : 0 < β) (ha : 0 ≤ α) (hX : 0 < X₁)
    (n₁ : X₁ ^ N * Real.exp (-1) ^ U' ≤ Real.exp (-1) ^ U * Real.exp (-1)) (h : α ≤ X₁ * β) :
    α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U := by
  have e1 : Real.exp (-1) < 1 := by
    have hh := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); simpa using hh
  have p1 : α ^ N ≤ X₁ ^ N * β ^ N := by rw [← mul_pow]; exact pow_le_pow_left₀ ha h N
  have q : 0 < β ^ N := pow_pos hb N
  have r : 0 < Real.exp (-1) ^ U := pow_pos (Real.exp_pos _) U
  calc α ^ N * Real.exp (-1) ^ U' ≤ X₁ ^ N * β ^ N * Real.exp (-1) ^ U' :=
        mul_le_mul_of_nonneg_right p1 (pow_nonneg (Real.exp_pos _).le _)
    _ = β ^ N * (X₁ ^ N * Real.exp (-1) ^ U') := by ring
    _ ≤ β ^ N * (Real.exp (-1) ^ U * Real.exp (-1)) := mul_le_mul_of_nonneg_left n₁ q.le
    _ < β ^ N * Real.exp (-1) ^ U := by
        rw [← mul_assoc]; exact mul_lt_of_lt_one_right (mul_pos q r) e1

theorem lt_mul_of_pow_mul_exp_neg_one_pow_lt {y α β : ℝ} {N U U' : ℕ} (hb : 0 < β) (hy : 0 < y)
    (n₂ : Real.exp (-1) ^ U ≤ y ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    (h : α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U) : α < y * β := by
  have e1 : Real.exp (-1) < 1 := by
    have hh := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); simpa using hh
  have q : 0 < β ^ N := pow_pos hb N
  have r : 0 < Real.exp (-1) ^ U' := pow_pos (Real.exp_pos _) U'
  have key : α ^ N * Real.exp (-1) ^ U' < (y * β) ^ N * Real.exp (-1) ^ U' := by
    calc α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U := h
      _ ≤ β ^ N * (y ^ N * Real.exp (-1) ^ U' * Real.exp (-1)) := mul_le_mul_of_nonneg_left n₂ q.le
      _ ≤ β ^ N * (y ^ N * Real.exp (-1) ^ U' * 1) := by
          gcongr
      _ = (y * β) ^ N * Real.exp (-1) ^ U' := by ring
  exact lt_of_pow_lt_pow_left₀ N (mul_pos hy hb).le (lt_of_mul_lt_mul_right key r.le)

end Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
