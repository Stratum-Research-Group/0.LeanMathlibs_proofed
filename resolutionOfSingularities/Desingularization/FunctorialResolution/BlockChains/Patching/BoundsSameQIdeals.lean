import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
import Desingularization.FunctorialResolution.BlockChains.Patching.MonomialBlowupStep
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K}

namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.modelBoundsTaylorNorm_self_of_isLogRegular_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (C : IsUniqueCenterInTube F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S) : ModelBoundsTaylorNorm F I I w :=
  C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H hI hI h g (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hI h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI h))
end IsUniqueCenterInTube

namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.exists_generator_toFun_eq_idealNorm_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {J S} (hJ : F.IsAdmissibleIdeal F.X J) (c : w.HasCenter S) (h : R₀ ≤ S)
    (p : IsPrincipalSubmodule S (span S (J R₀))) : ∃ f ∈ S, w.v f = Desingularization.LogRegularModels.idealNorm F.X J w ∧ span S (J R₀) = span S {f} := by
  obtain ⟨⟨f, hf, e⟩, pos, m⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hJ
  obtain ⟨g, hg⟩ := p
  have sub : J R₀ ⊆ S := fun x hx => h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)
  have hv := toFun_le_of_mem_span c sub pos.le m g (hg ▸ mem_span_singleton_self g)
  exact ⟨f, sub hf, e, eq_span_singleton_of_toFun_le c hg hv.1 (subset_span hf) (e ▸ pos) (e ▸ hv.2)⟩
end IsUniqueCenterInTube

namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.toFun_le_idealNorm_mul_of_mem_span_mul_span_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {B D S} (hB : F.IsAdmissibleIdeal F.X B) (hD : F.IsAdmissibleIdeal F.X D) (c : w.HasCenter S)
    (h : R₀ ≤ S) : ∀ x ∈ span S (B R₀) * span S (D R₀), x ∈ S ∧ w.v x ≤ Desingularization.LogRegularModels.idealNorm F.X B w * Desingularization.LogRegularModels.idealNorm F.X D w := by
  obtain ⟨-, p, m⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hB
  obtain ⟨-, p', m'⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hD
  have s : B R₀ ⊆ S := fun x hx => h (subset_of_isCoherentIdeal F.inv hB.1 C.mem hx)
  have s' : D R₀ ⊆ S := fun x hx => h (subset_of_isCoherentIdeal F.inv hD.1 C.mem hx)
  rw [span_mul_span]
  refine toFun_le_of_mem_span c ?_ (mul_pos p p').le ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact mul_mem (s hx) (s' hy)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    show w.v (x * y) ≤ _
    rw [w.mul _ (c.1 (s hx)) _ (c.1 (s' hy))]
    exact mul_le_mul (m x hx) (m' y hy) (w.nonneg _) p.le
end IsUniqueCenterInTube

namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.center_le_of_span_eq_mul_sup_mul_of_idealNorm_le_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {B D B' D' I S S₁} (hB : F.IsAdmissibleIdeal F.X B) (hD : F.IsAdmissibleIdeal F.X D)
    (hB' : F.IsAdmissibleIdeal F.X B') (hD' : F.IsAdmissibleIdeal F.X D') (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (h₁ : IsNormalizedBlowupCenterChart F B w S₁)
    (e : span S (I R₀) = span S (B R₀) * span S (D R₀) ⊔ span S (B' R₀) * span S (D' R₀))
    (n : Desingularization.LogRegularModels.idealNorm F.X B' w * Desingularization.LogRegularModels.idealNorm F.X D' w ≤ Desingularization.LogRegularModels.idealNorm F.X B w * Desingularization.LogRegularModels.idealNorm F.X D w) : S₁ ≤ S := by
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hB
  obtain ⟨⟨d, hd, ed⟩, p', -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hD
  obtain ⟨g, hg⟩ := C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI h
  have le := C.le_of_isCenterInBlowup h
  have hm : ∀ x ∈ B R₀, x * d ∈ span S (I R₀) := fun x hx =>
    e ▸ mem_sup_left (mul_mem_mul (subset_span hx) (subset_span hd))
  have vv : w.v (f * d) = Desingularization.LogRegularModels.idealNorm F.X B w * Desingularization.LogRegularModels.idealNorm F.X D w := by
    rw [w.mul _ (C.cen.1 (subset_of_isCoherentIdeal F.inv hB.1 C.mem hf)) _ (C.cen.1 (subset_of_isCoherentIdeal F.inv hD.1 C.mem hd)), ef, ed]
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.1 (show g ∈ _ from e ▸ hg ▸ mem_span_singleton_self g)
  have bx := C.toFun_le_idealNorm_mul_of_mem_span_mul_span_of_blockChain H hB hD h.2 le x hx
  have by' := C.toFun_le_idealNorm_mul_of_mem_span_mul_span_of_blockChain H hB' hD' h.2 le y hy
  have := eq_span_singleton_of_toFun_le h.2 hg (add_mem bx.1 by'.1) (hm f hf) (vv ▸ mul_pos p p')
    (vv ▸ (w.add _ (h.2.1 bx.1) _ (h.2.1 by'.1)).trans (max_le bx.2 (by'.2.trans n)))
  have d0 : d ≠ 0 := by rintro rfl; rw [toFun_zero C.cen] at ed; exact p'.ne ed
  refine C.le_of_isPrincipalSubmodule_of_blockChain H hB h₁ h ⟨f, le_antisymm (span_le.2 fun x hx => ?_) (span_mono (Set.singleton_subset_iff.2 hf))⟩
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (this ▸ hm x hx)
  refine mem_span_singleton.2 ⟨s, mul_right_cancel₀ d0 ?_⟩
  rw [← hs]; exact mul_assoc _ _ _
end IsUniqueCenterInTube

namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.isLogRegular_and_boundsSameQIdeals_of_span_eq_sup_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (C : IsUniqueCenterInTube F w R₀) {B β B' α I S S₁} {M : ℕ} (hB : F.IsAdmissibleIdeal F.X B)
    (hD : F.IsAdmissibleIdeal F.X (powIdeal β M)) (hB' : F.IsAdmissibleIdeal F.X B') (hD' : F.IsAdmissibleIdeal F.X (powIdeal α M)) (hI : F.IsAdmissibleIdeal F.X I)
    (h : IsNormalizedBlowupCenterChart F I w S) (h₁ : IsNormalizedBlowupCenterChart F B w S₁) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S₁) (hM : powIdeal F.π M R₀ ⊆ B R₀)
    (e : ∀ S, R₀ ≤ S → span S (I R₀) = span S (B R₀) * span S (powIdeal β M R₀) ⊔ span S (B' R₀) * span S (powIdeal α M R₀))
    (pβ : IsPrincipalSubmodule S₁ (span S₁ (β R₀))) (l : span S₁ (α R₀) ≤ span S₁ (β R₀) * span S₁ (F.π R₀)) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ BoundsSameQIdeals F B I w := by
  have le := C.le_of_isCenterInBlowup h₁
  have h1 : span S₁ (B' R₀) ≤ 1 := span_le.2 fun x hx =>
    mem_one.2 ⟨⟨x, le (subset_of_isCoherentIdeal F.inv hB'.1 C.mem hx)⟩, rfl⟩
  have h2 : span S₁ (F.π R₀) ^ M ≤ span S₁ (B R₀) := span_powIdeal le F.π M ▸ span_mono hM
  have h3 : span S₁ (B' R₀) * span S₁ (powIdeal α M R₀) ≤ span S₁ (B R₀) * span S₁ (powIdeal β M R₀) := by
    rw [span_powIdeal le, span_powIdeal le]
    calc _ ≤ 1 * (span S₁ (β R₀) * span S₁ (F.π R₀)) ^ M := mul_le_mul' h1 (pow_le_pow_left' l M)
      _ = span S₁ (F.π R₀) ^ M * span S₁ (β R₀) ^ M := by rw [one_mul, mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul' h2 le_rfl
  obtain ⟨⟨f, hf, ef⟩, -, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hB'
  obtain ⟨⟨d, hd, ed⟩, -, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hD'
  have n := (C.toFun_le_idealNorm_mul_of_mem_span_mul_span_of_blockChain H hB hD h₁.2 le _ (h3 (mul_mem_mul (subset_span hf) (subset_span hd)))).2
  rw [w.mul _ (C.cen.1 (subset_of_isCoherentIdeal F.inv hB'.1 C.mem hf)) _ (C.cen.1 (subset_of_isCoherentIdeal F.inv hD'.1 C.mem hd)), ef, ed] at n
  have := C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H hB hI h₁ h (C.center_le_of_span_eq_mul_sup_mul_of_idealNorm_le_of_blockChain H hB hD hB' hD' hI h h₁ (e S (C.le_of_isCenterInBlowup h)) n) g (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hI h₁.2 le (by
    rw [e S₁ le, sup_eq_left.2 h3, span_powIdeal le]; exact (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hB h₁).mul (pβ.pow M)))
  exact ⟨this.1, this.2.1⟩
end IsUniqueCenterInTube

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isStable_isPrincipalSubmodule_of_isMonomialSubmodule (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {I a b l} (hI : c.IsStable F.X I) (ha : c.IsStable F.X a)
    (hb : c.IsStable F.X b) (hl : c.IsStable F.X l)
    (lm : ∀ w R₀ S, IsUniqueCenterInTube F w R₀ → w.HasCenter S → R₀ ≤ S → IsPrincipalSubmodule S (span S (a R₀)) → IsPrincipalSubmodule S (span S (b R₀)) →
      IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (l R₀))) :
    ∃ I', c.IsStable F.X I' ∧ ∀ w R₀, IsUniqueCenterInTube F w R₀ → ModelBoundsTaylorNorm F I a w → ModelBoundsTaylorNorm F I b w → ∀ S, IsNormalizedBlowupCenterChart F I' w S →
      Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ BoundsSameQIdeals F I I' w ∧ IsPrincipalSubmodule S (span S (a R₀)) ∧ IsPrincipalSubmodule S (span S (b R₀)) ∧ IsPrincipalSubmodule S (span S (l R₀)) := by
  obtain ⟨I₁, _, h₁, -, -, s₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c hI ha
  obtain ⟨I₂, _, h₂, -, -, s₂⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₁ hb
  obtain ⟨I₃, _, h₃, -, -, s₃⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₂ hl
  refine ⟨I₃, h₃, fun w R₀ C sa sb S c₃ => ?_⟩
  obtain ⟨R, c₀, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
  obtain ⟨R₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₁.1
  obtain ⟨R₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₂.1
  obtain ⟨g₁, r₁⟩ := s₁.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C hI.1 h₁.1 c₀ (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 c₀ sa) c₁
  obtain ⟨g₂, r₂⟩ := s₂.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C h₁.1 h₂.1 c₁ g₁ c₂
  obtain ⟨g₃, r₃⟩ := s₃.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C h₂.1 h₃.1 c₂ g₂ c₃
  have l₂ := (s₂ w R₀ C _ _ c₁ g₁ c₂).2.1
  have l₃ := (s₃ w R₀ C _ _ c₂ g₂ c₃).2.1
  have pa := (s₁.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hI.1 ha.1 c₀ c₁ sa).span_of_le l₂
  have pb := s₂.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C h₁.1 hb.1 c₁ c₂ ((r₁ b hb.1).1 sb)
  exact ⟨g₃, fun J hJ => (r₁ J hJ).trans ((r₂ J hJ).trans (r₃ J hJ)), pa.span_of_le l₃, pb.span_of_le l₃,
    s₃.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C h₂.1 hl.1 c₂ c₃ (C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H h₂.1 hl.1 c₂ g₂ (lm w R₀ R₂ C c₂.2 (C.le_of_isCenterInBlowup c₂) pa pb))⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsSameQIdeals_of_boundsMutually (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {I₁ I₂} (h₁ : c.IsStable F.X I₁)
    (h₂ : c.IsStable F.X I₂) (C : IsUniqueCenterInTube F w R₀) (e : BoundsMutually F I₁ I₂ w) : BoundsSameQIdeals F I₁ I₂ w := by
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, y⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep_centers_eq_of_boundsMutually H hπ c h₁ h₂
  obtain ⟨R₁, r₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₁.1
  obtain ⟨R₂, r₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₂.1
  obtain ⟨S₁, c₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube b₁.1
  obtain ⟨S₂, c₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube b₂.1
  obtain rfl := y w C.tube e _ _ c₁ c₂
  intro J hJ
  rw [(t₁.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C h₁.1 b₁.1 r₁ (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H h₁.1 r₁ e.1) c₁).2 J hJ,
    (t₂.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C h₂.1 b₂.1 r₂ (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H h₂.1 r₂ e.2) c₂).2 J hJ, C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H b₁.1 c₁, C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H b₂.1 c₂]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsMutually_of_boundsSameQIdeals (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (C : IsUniqueCenterInTube F w R₀) {I₁ I₂ J} (h₁ : F.IsAdmissibleIdeal F.X I₁) (h₂ : F.IsAdmissibleIdeal F.X I₂)
    (hJ : F.IsAdmissibleIdeal F.X J) (s : ModelBoundsTaylorNorm F I₁ J w) (e : BoundsSameQIdeals F I₁ I₂ w) : BoundsMutually F I₁ I₂ w := by
  obtain ⟨R₁, r₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₁
  obtain ⟨R₂, r₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube h₂
  exact ⟨(e _ h₂).2 (C.modelBoundsTaylorNorm_self_of_isLogRegular_of_blockChain H hπ h₂ r₂ (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H h₂ r₂ ((e J hJ).1 s))), (e _ h₁).1 (C.modelBoundsTaylorNorm_self_of_isLogRegular_of_blockChain H hπ h₁ r₁ (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H h₁ r₁ s))⟩
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
