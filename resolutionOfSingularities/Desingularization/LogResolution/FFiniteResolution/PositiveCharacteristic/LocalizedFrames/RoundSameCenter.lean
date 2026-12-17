import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackIdeal
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace PullbackIdeals
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_isRestriction_idealNorm_eq_of_mem_tube (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {z R₁} (h₁ : R₁ ∈ B.space) (d₁ : Dominates z R₁) {y}
    (hd : Dominates z (y.map i)) {u : B.Point} (hu : u ∈ B.F.tube {z}) : u.HasCenterOn z ∧ u ∈ B.F.tube B.space ∧
      ∃ w, w ∈ A.F.tube {y} ∧ IsRestriction i u w ∧ ∀ J, IsCoherentIdeal A.space J → idealNorm B.F.X (pullbackIdeal i A.space J) u = A.idealNorm J w := by
  obtain ⟨h1, h2, _, rfl, cz⟩ := hu
  have hB : u ∈ B.F.tube B.space := ⟨h1, h2, R₁, h₁, hasCenter_of_dominates cz d₁⟩
  obtain ⟨w, hwt, hwr, -, hn, -⟩ := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hB
  exact ⟨cz, hB, w, ⟨hwt.1, hwt.2.1, y, rfl, hasCenter_of_isRestriction hwr cz hd⟩, hwr, hn⟩

theorem idealNorm_principalIdeal_pow (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.space) (M : ℕ) :
    idealNorm B.F.X (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨-, -, R, hR, cR⟩ := hu
  have hT : T ∈ R := mem_of_isCubeOneVariable Fm hc hR
  obtain ⟨⟨g, rfl, hg⟩, -⟩ := L.valuation_point.norm (J := principalIdeal (T ^ M)) B.F.var hR cR (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (pow_mem hT M)) rfl
  rw [hg, toFun_pow (cR.1 hT)]

theorem isPrincipalAt_pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) {R₀} (h₀ : R₀ ∈ A.space) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z)
    (hd : Dominates z (R₀.map i)) {a b : IdealSheaf k A.K} (ha : IsPrincipalAt (pullbackIdeal i A.space a) z)
    (hb : IsPrincipalAt (pullbackIdeal i A.space b) z) : IsPrincipalAt (pullbackIdeal i A.space (mulIdeal a b)) z := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f * g, ?_⟩
  rw [pullbackIdeal_eq_coe_span, pullbackIdeal_mulIdeal L.var A.F.var h₀ hz hd, hf, hg]
  simp only [spanIn, span_span, span_mul_span, Set.singleton_mul_singleton]

theorem isPrincipalAt_roundIdeal_of_mem_roundSpace (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) {s₀ H₀ a₀ b₀ c₀ s₁ H₁ a₁ b₁ c₁ : IdealSheaf k A.K}
    {V₀ V₁ : BirationalSpace k A.K} {M e₀ e₁ : ℕ} (hc : IsCubeOneVariable A B i T N) (r₀ : IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e₀)
    (r₁ : IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e₁) {y} (hy : y ∈ V₁) (pb : IsPrincipalAt (pullback A.space b₁) y)
    (pc : IsPrincipalAt (pullback A.space c₁) y) (hn : ∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w)
    {z} (hz : z ∈ roundSpace A B i T s₀ V₀ a₀ b₀ c₀ M) (hd : Dominates z (y.map i)) :
    IsPrincipalAt (pullback B.space (roundIdeal A B i T s₁ a₁ b₁ c₁ M)) z := by
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (isStable_roundIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hmod : B.F.IsNormalizedBlowup (normalizedBlowup B.space (roundIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨R₁, h₁, d₁, R₀, h₀, hdz, zl, hTz, -, -, ⟨f₀, hf₀⟩, ⟨g₀, hg₀⟩, -⟩ :=
    isPrincipalAt_of_isCenterOnModel_roundIdeal L Fm C hc hs₀ ha₀ hb₀ hc₀ ⟨hz.1, cz⟩
  obtain ⟨yl, Ry, hRy, dRy⟩ := exists_dominates_of_mem_normalizedBlowup L (r₁.op.1 hy)
  have ps₁ : IsPrincipalAt (pullback A.space s₁) y := (L.normalizedBlowup.var A.F.var hs₁.1.1).2.2.1 y (r₁.op.1 hy)
  have pp : ∀ J, IsPrincipalAt (pullbackIdeal i A.space J) z → IsPrincipalAt (pullback B.space (pullbackIdeal i A.space J)) z := by
    rintro J ⟨g, hg⟩
    exact ⟨g, by erw [pullback_pullbackIdeal L hc h₁ zl d₁]; exact hg⟩
  have qs := fun {J} (h : A.IsStable J) => (isStable_pullbackIdeal Fm hc h).1
  have ps := isPrincipalAt_pullbackIdeal L yl hRy dRy ps₁ zl hd
  have pb' := isPrincipalAt_pullbackIdeal L yl hRy dRy pb zl hd
  have pc' := isPrincipalAt_pullbackIdeal L yl hRy dRy pc zl hd
  obtain ⟨ma, hma, -, nma⟩ := C.cn.pr_mono hQ₀ (qs ha₀) hz.1 (pp _ ⟨f₀, hf₀⟩)
  obtain ⟨mb₀, hmb₀, -, nmb₀⟩ := C.cn.pr_mono hQ₀ (qs hb₀) hz.1 (pp _ ⟨g₀, hg₀⟩)
  obtain ⟨mb₁, hmb₁, -, nmb₁⟩ := C.cn.pr_mono hQ₀ (qs hb₁) hz.1 (pp _ pb')
  have pa : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a₁)) z := by
    refine C.cn.pr_of_norm hQ₀ (qs ha₁) hz.1 one_pos (mul_mem_monomials hma hmb₁) hmb₀ fun u' hu' => ?_
    obtain ⟨cz', -, w, hwy, -, hnm⟩ := exists_isRestriction_idealNorm_eq_of_mem_tube Fm hc h₁ d₁ hd hu'
    rw [pow_one, ← nmb₀ u' hu', u'.mul _ (cz'.1 hma.1) _ (cz'.1 hmb₁.1), ← nma u' hu', ← nmb₁ u' hu',
      hnm _ ha₁.1.1, hnm _ hb₀.1.1, hnm _ ha₀.1.1, hnm _ hb₁.1.1]
    exact (hn w hwy).symm
  have pa' : IsPrincipalAt (pullbackIdeal i A.space a₁) z := by
    obtain ⟨g, hg⟩ := pa
    erw [pullback_pullbackIdeal L hc h₁ zl d₁] at hg
    exact ⟨g, hg⟩
  have hW₁ := isStable_wallIdeal Fm C hc ha₁ hb₁ M
  have hMb : B.IsStable (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b₁)) := ((C.see.st B).2.2 _ _ hW₁.1 (isStable_pullbackIdeal Fm hc hb₁)).1
  have pT : IsPrincipalAt (pullback B.space (principalIdeal (T ^ M))) z := ⟨T ^ M, by
    rw [L.idls.pull_at B.F.var h₁ zl d₁]
    exact congrArg (fun N : Submodule z B.K => (N : Set B.K)) (span_span_of_le d₁.1 {T ^ M})⟩
  have pM : IsPrincipalAt (pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b₁))) z :=
    (C.cn.pr_mul hQ₀ hW₁.1.1 (qs hb₁) hz.1).2 ⟨pT, pp _ pb'⟩
  have key : ∀ u' ∈ B.F.tube {z}, idealNorm B.F.X (wallIdeal i A.space T M a₁ b₁) u' =
      idealNorm B.F.X (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b₁)) u' := by
    intro u' hu'
    obtain ⟨cz', hB, w, hwy, hwr, hnm⟩ := exists_isRestriction_idealNorm_eq_of_mem_tube Fm hc h₁ d₁ hd hu'
    obtain ⟨w'', -, W⟩ := (mem_roundSpace_iff_exists_isOverWall L Fm C hc r₀ hB ⟨hz.1, cz'⟩).1 hz
    have ew := eq_of_isRestriction W.2.2.1 hwr
    rw [ew] at W
    obtain ⟨_, rfl, cy⟩ := hwy.2.2
    have pos : 0 < A.idealNorm b₀ w := idealNorm_pos L hb₀.1 ⟨hwy.1, hwy.2.1, Ry, hRy, hasCenter_of_dominates cy dRy⟩
    have e1 : A.idealNorm a₁ w = u'.v T ^ M * A.idealNorm b₁ w := by
      have h := hn w hwy
      rw [← W.2.2.2] at h
      exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
    have cen : ∃ R ∈ B.F.X, u'.HasCenterOn R := hB.2.2
    have no := L.valuation_point.norm_ops (W := B.F.X) (I := mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b₁)) (J := pullbackIdeal i A.space a₁)
      B.F.var hMb.1.1 (qs ha₁).1 cen
    have no2 := L.valuation_point.norm_ops (W := B.F.X) (I := principalIdeal (T ^ M)) (J := pullbackIdeal i A.space b₁) B.F.var hW₁.1.1.1 (qs hb₁).1 cen
    unfold wallIdeal
    rw [no.2.1, no2.1, idealNorm_principalIdeal_pow L Fm hc hB, hnm _ hb₁.1.1, hnm _ ha₁.1.1, e1, max_self]
  have huz : u ∈ B.F.tube {z} := ⟨hu.1, hu.2.1, z, rfl, cz⟩
  have pw : IsPrincipalAt (pullback B.space (wallIdeal i A.space T M a₁ b₁)) z := by
    have e := C.cn.pr_of_le hQ₀ hW₁.2.1 hMb.1 hz.1 pM (fun u' hu' => (key u' hu').le) huz (key u huz)
    obtain ⟨g, hg⟩ := pM
    exact ⟨g, e.trans hg⟩
  have habc := isStable_mulIdeal C ha₁ hb₁ hc₁
  have pabc : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space (mulIdeal a₁ (mulIdeal b₁ c₁)))) z :=
    pp _ (isPrincipalAt_pullbackIdeal_mulIdeal L h₀ zl hdz pa' (isPrincipalAt_pullbackIdeal_mulIdeal L h₀ zl hdz pb' pc'))
  show IsPrincipalAt (pullback B.space (mulIdeal (pullbackIdeal i A.space s₁) (mulIdeal (pullbackIdeal i A.space (mulIdeal a₁ (mulIdeal b₁ c₁)))
    (wallIdeal i A.space T M a₁ b₁)))) z
  exact (C.cn.pr_mul hQ₀ (qs hs₁) ((C.see.st B).2.2 _ _ (isStable_pullbackIdeal Fm hc habc) hW₁.2).1.1 hz.1).2
    ⟨pp _ ps, (C.cn.pr_mul hQ₀ (qs habc) hW₁.2.1 hz.1).2 ⟨pabc, pw⟩⟩

end PullbackIdeals

theorem roundSameCenterOfSameRadius_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : RoundSameCenterOfSameRadius k := by
  intro A B i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e hc r₀ r₁ y hy pb₀ pc₀ pb₁ pc₁ hn z hz hd
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (PullbackIdeals.isStable_roundIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hQ₁ := (PullbackIdeals.isStable_roundIdeal Fm C hc hs₁ ha₁ hb₁ hc₁ M).1
  have hp1 := PullbackIdeals.isPrincipalAt_roundIdeal_of_mem_roundSpace L Fm C hc r₀ r₁ hy.2 pb₁ pc₁ hn hz hd
  have hmod : B.F.IsNormalizedBlowup (normalizedBlowup B.space (roundIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨z₁, hz₁, -⟩ := C.cn.ex hQ₁ hu
  have d : Dominates z z₁ := (C.cn.dom hQ₁ hQ₀ hu hz₁ ⟨hz.1, cz⟩).2 hp1
  have cf := Fm.cubeProperties A B i Unit _ _ hc
  obtain ⟨w, hwt, hwr, -, -, hdom⟩ := cf.2.2.2.2.2.2.1 u hu
  have cy : w.HasCenterOn y := PullbackIdeals.hasCenter_of_isRestriction hwr cz hd
  obtain ⟨w'', -, W⟩ := (PullbackIdeals.mem_roundSpace_iff_exists_isOverWall L Fm C hc r₀ hu ⟨hz.1, cz⟩).1 hz
  have ew := PullbackIdeals.eq_of_isRestriction W.2.2.1 hwr
  rw [ew] at W
  obtain ⟨yl, Ry, hRy, dRy⟩ := PullbackIdeals.exists_dominates_of_mem_normalizedBlowup L (r₁.op.1 hy.2)
  have hwy : w ∈ A.F.tube {y} := ⟨hwt.1, hwt.2.1, y, rfl, cy⟩
  have pos : 0 < A.idealNorm b₀ w := PullbackIdeals.idealNorm_pos L hb₀.1 hwt
  have e1 : u.v T ^ M * A.idealNorm b₁ w = A.idealNorm a₁ w := by
    have h := hn w hwy
    rw [← W.2.2.2] at h
    exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
  have hz₁X : z₁ ∈ roundSpace A B i T s₁ V₁ a₁ b₁ c₁ M :=
    (PullbackIdeals.mem_roundSpace_iff_exists_isOverWall L Fm C hc r₁ hu hz₁).2 ⟨w, ⟨hwt.1, hwt.2.1, y, hy.2, cy⟩, hu, hwt, hwr, e1⟩
  have hsP := PullbackIdeals.isStable_pullbackIdeal Fm hc hs₁
  obtain ⟨y', hy', -⟩ := C.cn.ex hsP.1 hu
  have d1 : Dominates y' (y.map i) := hdom s₁ hs₁.1 y y' ⟨r₁.op.1 hy.2, cy⟩ hy'
  obtain ⟨-, -, -, -, -, -, -, -, hps, -⟩ := PullbackIdeals.isPrincipalAt_of_isCenterOnModel_roundIdeal L Fm C hc hs₁ ha₁ hb₁ hc₁ hz₁
  have d2 : Dominates z₁ y' := (C.cn.dom hsP.1 hQ₁ hu hy' hz₁).2 hps
  have hp0 := PullbackIdeals.isPrincipalAt_roundIdeal_of_mem_roundSpace L Fm C hc r₁ r₀ hy.1 pb₀ pc₀ (fun w hw => (hn w hw).symm) hz₁X
    (PullbackIdeals.dominates_trans d2 d1)
  have d' : Dominates z₁ z := (C.cn.dom hQ₀ hQ₁ hu ⟨hz.1, cz⟩ hz₁).2 hp0
  have : z = z₁ := le_antisymm d'.1 d.1
  rw [this]
  exact hz₁X
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
