import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.DominationAndPullAlong
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace RoundIdealPullback
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_restriction_of_mem_tube (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {z R₁} (h₁ : R₁ ∈ B.space) (d₁ : Desingularization.LogRegularModels.Dominates z R₁) {y}
    (hd : Desingularization.LogRegularModels.Dominates z (y.map i)) {u : B.Point} (hu : u ∈ B.F.tube {z}) : u.HasCenter z ∧ u ∈ B.F.tube B.space ∧
      ∃ w, w ∈ A.F.tube {y} ∧ IsRestriction i u w ∧ ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.idealNorm B.F.X (pullAlong i A.space J) u = A.idealNorm J w := by
  obtain ⟨h1, h2, _, rfl, cz⟩ := hu
  have hB : u ∈ B.F.tube B.space := ⟨h1, h2, R₁, h₁, hasCenter_of_dominates cz d₁⟩
  obtain ⟨w, hwt, hwr, -, hn, -⟩ := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hB
  exact ⟨cz, hB, w, ⟨hwt.1, hwt.2.1, y, rfl, hasCenter_of_isRestriction_of_dominates hwr cz hd⟩, hwr, hn⟩

theorem idealNorm_principalIdeal_pow (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.space) (M : ℕ) :
    Desingularization.LogRegularModels.idealNorm B.F.X (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨-, -, R, hR, cR⟩ := hu
  have hT : T ∈ R := mem_of_isOneVariableCube Fm hc hR
  obtain ⟨⟨g, rfl, hg⟩, -⟩ := L.valuation_point.norm (J := principalIdeal (T ^ M)) B.F.var hR cR (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (pow_mem hT M)) rfl
  rw [hg, toFun_pow (cR.1 hT)]

theorem isPrincipalAt_pullAlong_mulIdeal (L : LocalAlgebraInputs k) {R₀} (h₀ : R₀ ∈ A.space) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    (hd : Desingularization.LogRegularModels.Dominates z (R₀.map i)) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : IsPrincipalAt (pullAlong i A.space a) z)
    (hb : IsPrincipalAt (pullAlong i A.space b) z) : IsPrincipalAt (pullAlong i A.space (mulIdeal a b)) z := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f * g, ?_⟩
  rw [pullAlong_eq_coe_span, span_pullAlong_mulIdeal L.var A.F.var h₀ hz hd, hf, hg]
  simp only [Desingularization.LogRegularModels.spanIn, span_span, span_mul_span, Set.singleton_mul_singleton]

theorem isPrincipalAt_pullback_roundIdeal_of_mem_roundSpace (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) {s₀ H₀ a₀ b₀ c₀ s₁ H₁ a₁ b₁ c₁ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {V₀ V₁ : Desingularization.LogRegularModels.Model k A.K} {M e₀ e₁ : ℕ} (hc : IsOneVariableCube A B i T N) (r₀ : IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e₀)
    (r₁ : IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e₁) {y} (hy : y ∈ V₁) (pb : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b₁) y)
    (pc : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c₁) y) (hn : ∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w)
    {z} (hz : z ∈ roundSpace A B i T s₀ V₀ a₀ b₀ c₀ M) (hd : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (roundIdeal A B i T s₁ a₁ b₁ c₁ M)) z := by
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (isStable_roundIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hmod : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space (roundIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_blowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨R₁, h₁, d₁, R₀, h₀, hdz, zl, hTz, -, -, ⟨f₀, hf₀⟩, ⟨g₀, hg₀⟩, -⟩ :=
    isPrincipalAt_pullAlong_of_isModelCenter_roundIdeal L Fm C hc hs₀ ha₀ hb₀ hc₀ ⟨hz.1, cz⟩
  obtain ⟨yl, Ry, hRy, dRy⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup L (r₁.op.1 hy)
  have ps₁ : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s₁) y := (L.normalizedBlowupChartDescription.var A.F.var hs₁.1.1).2.2.1 y (r₁.op.1 hy)
  have pp : ∀ J, IsPrincipalAt (pullAlong i A.space J) z → IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J)) z := by
    rintro J ⟨g, hg⟩
    exact ⟨g, by erw [pullback_pullAlong L hc h₁ zl d₁]; exact hg⟩
  have qs := fun {J} (h : A.IsStable J) => (isStable_pullAlong Fm hc h).1
  have ps := isPrincipalAt_pullAlong_of_isPrincipalAt_pullback L yl hRy dRy ps₁ zl hd
  have pb' := isPrincipalAt_pullAlong_of_isPrincipalAt_pullback L yl hRy dRy pb zl hd
  have pc' := isPrincipalAt_pullAlong_of_isPrincipalAt_pullback L yl hRy dRy pc zl hd
  obtain ⟨ma, hma, -, nma⟩ := C.cn.pr_mono hQ₀ (qs ha₀) hz.1 (pp _ ⟨f₀, hf₀⟩)
  obtain ⟨mb₀, hmb₀, -, nmb₀⟩ := C.cn.pr_mono hQ₀ (qs hb₀) hz.1 (pp _ ⟨g₀, hg₀⟩)
  obtain ⟨mb₁, hmb₁, -, nmb₁⟩ := C.cn.pr_mono hQ₀ (qs hb₁) hz.1 (pp _ pb')
  have pa : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a₁)) z := by
    refine C.cn.pr_of_norm hQ₀ (qs ha₁) hz.1 one_pos (mul_mem_monomials hma hmb₁) hmb₀ fun u' hu' => ?_
    obtain ⟨cz', -, w, hwy, -, hnm⟩ := exists_restriction_of_mem_tube Fm hc h₁ d₁ hd hu'
    rw [pow_one, ← nmb₀ u' hu', u'.mul _ (cz'.1 hma.1) _ (cz'.1 hmb₁.1), ← nma u' hu', ← nmb₁ u' hu',
      hnm _ ha₁.1.1, hnm _ hb₀.1.1, hnm _ ha₀.1.1, hnm _ hb₁.1.1]
    exact (hn w hwy).symm
  have pa' : IsPrincipalAt (pullAlong i A.space a₁) z := by
    obtain ⟨g, hg⟩ := pa
    erw [pullback_pullAlong L hc h₁ zl d₁] at hg
    exact ⟨g, hg⟩
  have hW₁ := isStable_wallIdeal Fm C hc ha₁ hb₁ M
  have hMb : B.IsStable (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b₁)) := ((C.see.st B).2.2 _ _ hW₁.1 (isStable_pullAlong Fm hc hb₁)).1
  have pT : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (principalIdeal (T ^ M))) z := ⟨T ^ M, by
    rw [L.idls.pull_at B.F.var h₁ zl d₁]
    exact congrArg (fun N : Submodule z B.K => (N : Set B.K)) (span_coe_span_of_le d₁.1 {T ^ M})⟩
  have pM : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b₁))) z :=
    (C.cn.pr_mul hQ₀ hW₁.1.1 (qs hb₁) hz.1).2 ⟨pT, pp _ pb'⟩
  have key : ∀ u' ∈ B.F.tube {z}, Desingularization.LogRegularModels.idealNorm B.F.X (wallIdeal i A.space T M a₁ b₁) u' =
      Desingularization.LogRegularModels.idealNorm B.F.X (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b₁)) u' := by
    intro u' hu'
    obtain ⟨cz', hB, w, hwy, hwr, hnm⟩ := exists_restriction_of_mem_tube Fm hc h₁ d₁ hd hu'
    obtain ⟨w'', -, W⟩ := (mem_roundSpace_iff L Fm C hc r₀ hB ⟨hz.1, cz'⟩).1 hz
    have ew := eq_of_isRestriction W.2.2.1 hwr
    rw [ew] at W
    obtain ⟨_, rfl, cy⟩ := hwy.2.2
    have pos : 0 < A.idealNorm b₀ w := idealNorm_pos_of_isAdmissibleIdeal L hb₀.1 ⟨hwy.1, hwy.2.1, Ry, hRy, hasCenter_of_dominates cy dRy⟩
    have e1 : A.idealNorm a₁ w = u'.v T ^ M * A.idealNorm b₁ w := by
      have h := hn w hwy
      rw [← W.2.2.2] at h
      exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
    have cen : ∃ R ∈ B.F.X, u'.HasCenter R := hB.2.2
    have no := L.valuation_point.norm_ops (W := B.F.X) (I := mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b₁)) (J := pullAlong i A.space a₁)
      B.F.var hMb.1.1 (qs ha₁).1 cen
    have no2 := L.valuation_point.norm_ops (W := B.F.X) (I := principalIdeal (T ^ M)) (J := pullAlong i A.space b₁) B.F.var hW₁.1.1.1 (qs hb₁).1 cen
    unfold wallIdeal
    rw [no.2.1, no2.1, idealNorm_principalIdeal_pow L Fm hc hB, hnm _ hb₁.1.1, hnm _ ha₁.1.1, e1, max_self]
  have huz : u ∈ B.F.tube {z} := ⟨hu.1, hu.2.1, z, rfl, cz⟩
  have pw : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space T M a₁ b₁)) z := by
    have e := C.cn.pr_of_le hQ₀ hW₁.2.1 hMb.1 hz.1 pM (fun u' hu' => (key u' hu').le) huz (key u huz)
    obtain ⟨g, hg⟩ := pM
    exact ⟨g, e.trans hg⟩
  have habc := isStable_mulIdeal C ha₁ hb₁ hc₁
  have pabc : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal a₁ (mulIdeal b₁ c₁)))) z :=
    pp _ (isPrincipalAt_pullAlong_mulIdeal L h₀ zl hdz pa' (isPrincipalAt_pullAlong_mulIdeal L h₀ zl hdz pb' pc'))
  show IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong i A.space s₁) (mulIdeal (pullAlong i A.space (mulIdeal a₁ (mulIdeal b₁ c₁)))
    (wallIdeal i A.space T M a₁ b₁)))) z
  exact (C.cn.pr_mul hQ₀ (qs hs₁) ((C.see.st B).2.2 _ _ (isStable_pullAlong Fm hc habc) hW₁.2).1.1 hz.1).2
    ⟨pp _ ps, (C.cn.pr_mul hQ₀ (qs habc) hW₁.2.1 hz.1).2 ⟨pabc, pw⟩⟩

end RoundIdealPullback

theorem roundCentersAgreeOfSameRadius_of_normCalculus (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) : RoundSpacesAgreeAtCommonPoint k := by
  intro A B i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e hc r₀ r₁ y hy pb₀ pc₀ pb₁ pc₁ hn z hz hd
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (RoundIdealPullback.isStable_roundIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hQ₁ := (RoundIdealPullback.isStable_roundIdeal Fm C hc hs₁ ha₁ hb₁ hc₁ M).1
  have hp1 := RoundIdealPullback.isPrincipalAt_pullback_roundIdeal_of_mem_roundSpace L Fm C hc r₀ r₁ hy.2 pb₁ pc₁ hn hz hd
  have hmod : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space (roundIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_blowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨z₁, hz₁, -⟩ := C.cn.ex hQ₁ hu
  have d : Desingularization.LogRegularModels.Dominates z z₁ := (C.cn.dom hQ₁ hQ₀ hu hz₁ ⟨hz.1, cz⟩).2 hp1
  have cf := Fm.cubeProperties A B i Unit _ _ hc
  obtain ⟨w, hwt, hwr, -, -, hdom⟩ := cf.2.2.2.2.2.2.1 u hu
  have cy : w.HasCenter y := RoundIdealPullback.hasCenter_of_isRestriction_of_dominates hwr cz hd
  obtain ⟨w'', -, W⟩ := (RoundIdealPullback.mem_roundSpace_iff L Fm C hc r₀ hu ⟨hz.1, cz⟩).1 hz
  have ew := RoundIdealPullback.eq_of_isRestriction W.2.2.1 hwr
  rw [ew] at W
  obtain ⟨yl, Ry, hRy, dRy⟩ := RoundIdealPullback.isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup L (r₁.op.1 hy.2)
  have hwy : w ∈ A.F.tube {y} := ⟨hwt.1, hwt.2.1, y, rfl, cy⟩
  have pos : 0 < A.idealNorm b₀ w := RoundIdealPullback.idealNorm_pos_of_isAdmissibleIdeal L hb₀.1 hwt
  have e1 : u.v T ^ M * A.idealNorm b₁ w = A.idealNorm a₁ w := by
    have h := hn w hwy
    rw [← W.2.2.2] at h
    exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
  have hz₁X : z₁ ∈ roundSpace A B i T s₁ V₁ a₁ b₁ c₁ M :=
    (RoundIdealPullback.mem_roundSpace_iff L Fm C hc r₁ hu hz₁).2 ⟨w, ⟨hwt.1, hwt.2.1, y, hy.2, cy⟩, hu, hwt, hwr, e1⟩
  have hsP := RoundIdealPullback.isStable_pullAlong Fm hc hs₁
  obtain ⟨y', hy', -⟩ := C.cn.ex hsP.1 hu
  have d1 : Desingularization.LogRegularModels.Dominates y' (y.map i) := hdom s₁ hs₁.1 y y' ⟨r₁.op.1 hy.2, cy⟩ hy'
  obtain ⟨-, -, -, -, -, -, -, -, hps, -⟩ := RoundIdealPullback.isPrincipalAt_pullAlong_of_isModelCenter_roundIdeal L Fm C hc hs₁ ha₁ hb₁ hc₁ hz₁
  have d2 : Desingularization.LogRegularModels.Dominates z₁ y' := (C.cn.dom hsP.1 hQ₁ hu hy' hz₁).2 hps
  have hp0 := RoundIdealPullback.isPrincipalAt_pullback_roundIdeal_of_mem_roundSpace L Fm C hc r₁ r₀ hy.1 pb₀ pc₀ (fun w hw => (hn w hw).symm) hz₁X
    (RoundIdealPullback.dominates_trans d2 d1)
  have d' : Desingularization.LogRegularModels.Dominates z₁ z := (C.cn.dom hQ₀ hQ₁ hu ⟨hz.1, cz⟩ hz₁).2 hp0
  have : z = z₁ := le_antisymm d'.1 d.1
  rw [this]
  exact hz₁X
end Desingularization.SemistableReduction.Cubes
