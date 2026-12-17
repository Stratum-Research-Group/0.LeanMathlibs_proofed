import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.OneVariableCubePullbacks
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace PullbackIdeal
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_restriction_of_mem_tube (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {z R₁} (h₁ : R₁ ∈ B.variety) (d₁ : Dominates z R₁) {y}
    (hd : Dominates z (y.map (i.restrictScalars vk.integer))) {u : B.Point} (hu : u ∈ B.F.tube {z}) : u.HasCenter z ∧ u ∈ B.F.tube B.variety ∧
      ∃ w, w ∈ A.F.tube {y} ∧ IsRestriction i u w ∧ ∀ J, IsCoherentIdealSheaf A.variety J → idealNorm B.F.X (pullbackIdeal i A.variety J) u = A.idealNorm J w := by
  obtain ⟨h1, h2, _, rfl, cz⟩ := hu
  have hB : u ∈ B.F.tube B.variety := ⟨h1, h2, R₁, h₁, hasCenter_of_dominates cz d₁⟩
  obtain ⟨w, hwt, hwr, -, hn, -⟩ := (Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hB
  exact ⟨cz, hB, w, ⟨hwt.1, hwt.2.1, y, rfl, hasCenter_of_isRestriction_of_dominates hwr cz hd⟩, hwr, hn⟩

theorem idealNorm_principalIdeal_pow (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.variety) (M : ℕ) :
    idealNorm B.F.X (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨-, -, R, hR, cR⟩ := hu
  have hT : T ∈ R := mem_of_isCubeInOneVariable Fm hc hR
  obtain ⟨⟨g, rfl, hg⟩, -⟩ := L.valuation_point.norm (J := principalIdeal (T ^ M)) B.F.var hR cR (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (pow_mem hT M)) rfl
  rw [hg, toFun_pow (cR.1 hT)]

theorem isPrincipalAt_pullbackIdeal_idealMul (L : AlgebraicLemmas vk) {R₀} (h₀ : R₀ ∈ A.variety) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) {a b : IdealSheaf vk A.K} (ha : IsPrincipalAt (pullbackIdeal i A.variety a) z)
    (hb : IsPrincipalAt (pullbackIdeal i A.variety b) z) : IsPrincipalAt (pullbackIdeal i A.variety (idealMul a b)) z := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨f * g, ?_⟩
  rw [pullbackIdeal_eq_coe_span_self, span_pullbackIdeal_idealMul L.var A.F.var h₀ hz hd, hf, hg]
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span, span_mul_span, Set.singleton_mul_singleton]

theorem isPrincipalAt_wallBlowupIdeal_of_mem_wallBlowup (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) {s₀ H₀ a₀ b₀ c₀ s₁ H₁ a₁ b₁ c₁ : IdealSheaf vk A.K}
    {V₀ V₁ : ModelSpace vk A.K} {M e₀ e₁ : ℕ} (hc : IsCubeInOneVariable A B i T N) (r₀ : IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e₀)
    (r₁ : IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e₁) {y} (hy : y ∈ V₁) (pb : IsPrincipalAt (pullback A.variety b₁) y)
    (pc : IsPrincipalAt (pullback A.variety c₁) y) (hn : ∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w)
    {z} (hz : z ∈ wallBlowup A B i T s₀ V₀ a₀ b₀ c₀ M) (hd : Dominates z (y.map (i.restrictScalars vk.integer))) :
    IsPrincipalAt (pullback B.variety (wallBlowupIdeal A B i T s₁ a₁ b₁ c₁ M)) z := by
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (isStableIdeal_wallBlowupIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hmod : B.F.IsAdmissibleBlowup (normalizedBlowup B.variety (wallBlowupIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨R₁, h₁, d₁, R₀, h₀, hdz, zl, hTz, -, -, ⟨f₀, hf₀⟩, ⟨g₀, hg₀⟩, -⟩ :=
    isPrincipalAt_of_isCenterOnModel L Fm C hc hs₀ ha₀ hb₀ hc₀ ⟨hz.1, cz⟩
  obtain ⟨yl, Ry, hRy, dRy⟩ := isLocalSubalgebra_and_exists_dominates_of_mem L (r₁.op.1 hy)
  have ps₁ : IsPrincipalAt (pullback A.variety s₁) y := (L.normalizedBlowup_properties.var A.F.var hs₁.1.1).2.2.1 y (r₁.op.1 hy)
  have pp : ∀ J, IsPrincipalAt (pullbackIdeal i A.variety J) z → IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety J)) z := by
    rintro J ⟨g, hg⟩
    exact ⟨g, by erw [pullback_pullbackIdeal L hc h₁ zl d₁]; exact hg⟩
  have qs := fun {J} (h : A.IsStableIdeal J) => (isStableIdeal_pullbackIdeal Fm hc h).1
  have ps := isPrincipalAt_pullbackIdeal_of_dominates L yl hRy dRy ps₁ zl hd
  have pb' := isPrincipalAt_pullbackIdeal_of_dominates L yl hRy dRy pb zl hd
  have pc' := isPrincipalAt_pullbackIdeal_of_dominates L yl hRy dRy pc zl hd
  obtain ⟨ma, hma, -, nma⟩ := C.cn.pr_mono hQ₀ (qs ha₀) hz.1 (pp _ ⟨f₀, hf₀⟩)
  obtain ⟨mb₀, hmb₀, -, nmb₀⟩ := C.cn.pr_mono hQ₀ (qs hb₀) hz.1 (pp _ ⟨g₀, hg₀⟩)
  obtain ⟨mb₁, hmb₁, -, nmb₁⟩ := C.cn.pr_mono hQ₀ (qs hb₁) hz.1 (pp _ pb')
  have pa : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a₁)) z := by
    refine C.cn.pr_of_norm hQ₀ (qs ha₁) hz.1 one_pos (mul_mem_monomials hma hmb₁) hmb₀ fun u' hu' => ?_
    obtain ⟨cz', -, w, hwy, -, hnm⟩ := exists_restriction_of_mem_tube Fm hc h₁ d₁ hd hu'
    rw [pow_one, ← nmb₀ u' hu', u'.mul _ (cz'.1 hma.1) _ (cz'.1 hmb₁.1), ← nma u' hu', ← nmb₁ u' hu',
      hnm _ ha₁.1.1, hnm _ hb₀.1.1, hnm _ ha₀.1.1, hnm _ hb₁.1.1]
    exact (hn w hwy).symm
  have pa' : IsPrincipalAt (pullbackIdeal i A.variety a₁) z := by
    obtain ⟨g, hg⟩ := pa
    erw [pullback_pullbackIdeal L hc h₁ zl d₁] at hg
    exact ⟨g, hg⟩
  have hW₁ := isStableIdeal_principalIdeal_pow_and_levelIdeal Fm C hc ha₁ hb₁ M
  have hMb : B.IsStableIdeal (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b₁)) := ((C.see.st B).2.2 _ _ hW₁.1 (isStableIdeal_pullbackIdeal Fm hc hb₁)).1
  have pT : IsPrincipalAt (pullback B.variety (principalIdeal (T ^ M))) z := ⟨T ^ M, by
    rw [L.idls.pull_at B.F.var h₁ zl d₁]
    exact congrArg (fun N : Submodule z B.K => (N : Set B.K)) (span_span_of_le d₁.1 {T ^ M})⟩
  have pM : IsPrincipalAt (pullback B.variety (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b₁))) z :=
    (C.cn.pr_mul hQ₀ hW₁.1.1 (qs hb₁) hz.1).2 ⟨pT, pp _ pb'⟩
  have key : ∀ u' ∈ B.F.tube {z}, idealNorm B.F.X (levelIdeal i A.variety T M a₁ b₁) u' =
      idealNorm B.F.X (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b₁)) u' := by
    intro u' hu'
    obtain ⟨cz', hB, w, hwy, hwr, hnm⟩ := exists_restriction_of_mem_tube Fm hc h₁ d₁ hd hu'
    obtain ⟨w'', -, W⟩ := (mem_wallBlowup_iff_liesOverOnWall L Fm C hc r₀ hB ⟨hz.1, cz'⟩).1 hz
    have ew := eq_of_isRestriction W.2.2.1 hwr
    rw [ew] at W
    obtain ⟨_, rfl, cy⟩ := hwy.2.2
    have pos : 0 < A.idealNorm b₀ w := idealNorm_pos_of_isAdmissibleIdeal L hb₀.1 ⟨hwy.1, hwy.2.1, Ry, hRy, hasCenter_of_dominates cy dRy⟩
    have e1 : A.idealNorm a₁ w = u'.v T ^ M * A.idealNorm b₁ w := by
      have h := hn w hwy
      rw [← W.2.2.2] at h
      exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
    have cen : ∃ R ∈ B.F.X, u'.HasCenter R := hB.2.2
    have no := L.valuation_point.norm_ops (W := B.F.X) (I := idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b₁)) (J := pullbackIdeal i A.variety a₁)
      B.F.var hMb.1.1 (qs ha₁).1 cen
    have no2 := L.valuation_point.norm_ops (W := B.F.X) (I := principalIdeal (T ^ M)) (J := pullbackIdeal i A.variety b₁) B.F.var hW₁.1.1.1 (qs hb₁).1 cen
    unfold levelIdeal
    rw [no.2.1, no2.1, idealNorm_principalIdeal_pow L Fm hc hB, hnm _ hb₁.1.1, hnm _ ha₁.1.1, e1, max_self]
  have huz : u ∈ B.F.tube {z} := ⟨hu.1, hu.2.1, z, rfl, cz⟩
  have pw : IsPrincipalAt (pullback B.variety (levelIdeal i A.variety T M a₁ b₁)) z := by
    have e := C.cn.pr_of_le hQ₀ hW₁.2.1 hMb.1 hz.1 pM (fun u' hu' => (key u' hu').le) huz (key u huz)
    obtain ⟨g, hg⟩ := pM
    exact ⟨g, e.trans hg⟩
  have habc := isStableIdeal_idealMul_idealMul C ha₁ hb₁ hc₁
  have pabc : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety (idealMul a₁ (idealMul b₁ c₁)))) z :=
    pp _ (isPrincipalAt_pullbackIdeal_idealMul L h₀ zl hdz pa' (isPrincipalAt_pullbackIdeal_idealMul L h₀ zl hdz pb' pc'))
  show IsPrincipalAt (pullback B.variety (idealMul (pullbackIdeal i A.variety s₁) (idealMul (pullbackIdeal i A.variety (idealMul a₁ (idealMul b₁ c₁)))
    (levelIdeal i A.variety T M a₁ b₁)))) z
  exact (C.cn.pr_mul hQ₀ (qs hs₁) ((C.see.st B).2.2 _ _ (isStableIdeal_pullbackIdeal Fm hc habc) hW₁.2).1.1 hz.1).2
    ⟨pp _ ps, (C.cn.pr_mul hQ₀ (qs habc) hW₁.2.1 hz.1).2 ⟨pabc, pw⟩⟩

end PullbackIdeal

theorem wallBlowupIndependentOfRadius (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) : WallBlowupIndependentOfRadius vk := by
  intro A B i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e hc r₀ r₁ y hy pb₀ pc₀ pb₁ pc₁ hn z hz hd
  obtain ⟨hs₀, -, ha₀, hb₀, hc₀⟩ := r₀.st
  obtain ⟨hs₁, -, ha₁, hb₁, hc₁⟩ := r₁.st
  have hQ₀ := (PullbackIdeal.isStableIdeal_wallBlowupIdeal Fm C hc hs₀ ha₀ hb₀ hc₀ M).1
  have hQ₁ := (PullbackIdeal.isStableIdeal_wallBlowupIdeal Fm C hc hs₁ ha₁ hb₁ hc₁ M).1
  have hp1 := PullbackIdeal.isPrincipalAt_wallBlowupIdeal_of_mem_wallBlowup L Fm C hc r₀ r₁ hy.2 pb₁ pc₁ hn hz hd
  have hmod : B.F.IsAdmissibleBlowup (normalizedBlowup B.variety (wallBlowupIdeal A B i T s₀ a₀ b₀ c₀ M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hQ₀
  obtain ⟨⟨u, hu, -, cz⟩, -⟩ := L.model.surj hmod hz.1
  obtain ⟨z₁, hz₁, -⟩ := C.cn.ex hQ₁ hu
  have d : Dominates z z₁ := (C.cn.dom hQ₁ hQ₀ hu hz₁ ⟨hz.1, cz⟩).2 hp1
  have cf := Fm.cube_properties A B i Unit _ _ hc
  obtain ⟨w, hwt, hwr, -, -, hdom⟩ := cf.2.2.2.2.2.2.1 u hu
  have cy : w.HasCenter y := PullbackIdeal.hasCenter_of_isRestriction_of_dominates hwr cz hd
  obtain ⟨w'', -, W⟩ := (PullbackIdeal.mem_wallBlowup_iff_liesOverOnWall L Fm C hc r₀ hu ⟨hz.1, cz⟩).1 hz
  have ew := PullbackIdeal.eq_of_isRestriction W.2.2.1 hwr
  rw [ew] at W
  obtain ⟨yl, Ry, hRy, dRy⟩ := PullbackIdeal.isLocalSubalgebra_and_exists_dominates_of_mem L (r₁.op.1 hy.2)
  have hwy : w ∈ A.F.tube {y} := ⟨hwt.1, hwt.2.1, y, rfl, cy⟩
  have pos : 0 < A.idealNorm b₀ w := PullbackIdeal.idealNorm_pos_of_isAdmissibleIdeal L hb₀.1 hwt
  have e1 : u.v T ^ M * A.idealNorm b₁ w = A.idealNorm a₁ w := by
    have h := hn w hwy
    rw [← W.2.2.2] at h
    exact mul_right_cancel₀ pos.ne' (by rw [← h]; ring)
  have hz₁X : z₁ ∈ wallBlowup A B i T s₁ V₁ a₁ b₁ c₁ M :=
    (PullbackIdeal.mem_wallBlowup_iff_liesOverOnWall L Fm C hc r₁ hu hz₁).2 ⟨w, ⟨hwt.1, hwt.2.1, y, hy.2, cy⟩, hu, hwt, hwr, e1⟩
  have hsP := PullbackIdeal.isStableIdeal_pullbackIdeal Fm hc hs₁
  obtain ⟨y', hy', -⟩ := C.cn.ex hsP.1 hu
  have d1 : Dominates y' (y.map (i.restrictScalars vk.integer)) := hdom s₁ hs₁.1 y y' ⟨r₁.op.1 hy.2, cy⟩ hy'
  obtain ⟨-, -, -, -, -, -, -, -, hps, -⟩ := PullbackIdeal.isPrincipalAt_of_isCenterOnModel L Fm C hc hs₁ ha₁ hb₁ hc₁ hz₁
  have d2 : Dominates z₁ y' := (C.cn.dom hsP.1 hQ₁ hu hy' hz₁).2 hps
  have hp0 := PullbackIdeal.isPrincipalAt_wallBlowupIdeal_of_mem_wallBlowup L Fm C hc r₁ r₀ hy.1 pb₀ pc₀ (fun w hw => (hn w hw).symm) hz₁X
    (PullbackIdeal.dominates_trans d2 d1)
  have d' : Dominates z₁ z := (C.cn.dom hQ₀ hQ₁ hu ⟨hz.1, cz⟩ hz₁).2 hp0
  have : z = z₁ := le_antisymm d'.1 d.1
  rw [this]
  exact hz₁X
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
