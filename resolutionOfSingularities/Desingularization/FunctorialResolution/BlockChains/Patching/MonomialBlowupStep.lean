import Desingularization.SemistableReduction.Patching.MonomialBlowupStep
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {I J} (hI : c.IsStable F.X I) (hJ : c.IsStable F.X J) :
    ∃ I' V, c.IsStable F.X I' ∧ IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) (goodLocus F I) V ∧ F.G.IsCoveredByInvariantCharts V ∧ IsMonomialBlowupStep F I J I' V := by
  rcases (goodLocus F I).eq_empty_or_nonempty with he | hne
  · refine ⟨I, ∅, hI, ⟨I, fun A _ hA => ?_, by simp [he], by simp [he, Desingularization.LogRegularModels.normalizedBlowup]⟩, fun _ h => h.elim, ?_⟩
    · rw [he] at hA; exact (hA ⟨⊥, Ideal.isPrime_bot, rfl⟩).elim
    · intro w R₀ C R S h g _
      exact (show R ∈ (∅ : Desingularization.LogRegularModels.Model k K) from he ▸ ⟨h.1, g⟩).elim
  have hW : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X I) := ⟨I, hI.1, rfl⟩
  obtain ⟨vW, iW, -⟩ := H.nv K j F F.X I F.var F.inv hI.1.1 hI.1.2.1
  obtain ⟨oG, iG, -⟩ := H.go K j F _ hW
  obtain ⟨MI, qM, hM, -⟩ := H.mm K j F _ _ _ hW oG iG (fun R h => h.2) (H.pq K j F _ _ J hW oG hJ.1)
  obtain ⟨c', -, hc'⟩ := H.cl K j F _ _ c I (H.sm K j F) (isOpenSubspace_of_subset F.inv subset_rfl) F.inv hI
  obtain ⟨qC, eC⟩ := H.cu K j F _ _ MI hW oG hne iG qM
  have st := (H.sb K j F _ _ c' hW (isOpenSubspace_of_subset iW subset_rfl) iW).2.1 _ MI oG hne iG qM
    (H.mst K j F _ c' _ MI hπ hW oG fun R h => (hM R h).2)
  obtain ⟨I', d, sI', eN, eP⟩ := H.bb K j F c I c' _ hI hc'
    ⟨qC, fun m hm R hR p hp f hf e => subset_integralClosureIdeal _ _ (st m hm R hR p hp f hf e)⟩
  obtain ⟨-, iV, pV, -⟩ := H.nv K j F _ MI (H.ov K _ _ vW oG hne) iG qM.1 qM.2.1
  refine ⟨I', Desingularization.LogRegularModels.normalizedBlowup (goodLocus F I) MI, sI', ⟨MI, qM.1, fun R h => (hM R h).2, rfl⟩, iV, ?_⟩
  intro w R₀ C R S h g h'
  have hR : R ∈ goodLocus F I := ⟨h.1, g⟩
  have un : ∀ R₁ ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I, Desingularization.LogRegularModels.Dominates S R₁ → R₁ = R := fun R₁ a b =>
    (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨a, hasCenter_of_dominates h'.2 b⟩ h
  have hS := h'.1
  rw [eN] at hS
  obtain ⟨R₁, h1, x, hx, x0, A, hA, s, dm⟩ := hS
  obtain rfl := un R₁ h1 dm
  have e := eC R₁ hR
  have hV : S ∈ Desingularization.LogRegularModels.normalizedBlowup (goodLocus F I) MI := ⟨R₁, hR, x, e ▸ hx, x0, A, e ▸ hA, s, dm⟩
  refine ⟨hV, dm.1, MI R₁, d, subset_of_isCoherentIdeal iG qM.1 hR, ?_, ?_, ?_, ?_⟩
  · rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]; exact (hM R₁ hR).1
  · refine ⟨_, Set.inter_subset_right (s := MI R₁), SetLike.coe_injective ?_⟩
    exact (spanIn_eq_self_of_isCoherentIdeal iG qM.1 hR).trans (hM R₁ hR).2
  · have := congrArg (span R₁) (eP R₁ h1)
    rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl, C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, e] at this
  · obtain ⟨y, hy⟩ := pV S hV
    refine ⟨y, SetLike.coe_injective (Eq.trans ?_ hy)⟩
    unfold Desingularization.LogRegularModels.pullback Desingularization.LogRegularModels.spanIn
    congr 2
    ext f
    exact ⟨fun a => ⟨R₁, hR, dm, a⟩, fun ⟨R', a, b, e⟩ => un R' a.1 b ▸ e⟩

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K} {I J I' : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} {R S : Subalgebra k K}

namespace IsMonomialBlowupStep
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsMonomialBlowupStep.isMonomialSubmodule_span_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (s : IsMonomialBlowupStep F I J I' V) (C : IsUniqueCenterInTube F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (h : IsNormalizedBlowupCenterChart F I w R) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (h' : IsNormalizedBlowupCenterChart F I' w S) : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (I' R₀)) := by
  obtain ⟨-, -, B, d, -, -, m, e, -⟩ := s w R₀ C R S h g h'
  rw [e]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hI h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI h)).pow_mul m d
end IsMonomialBlowupStep

namespace IsMonomialBlowupStep
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsMonomialBlowupStep.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (s : IsMonomialBlowupStep F I J I' V) (C : IsUniqueCenterInTube F w R₀) (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J)
    (h : IsNormalizedBlowupCenterChart F I w R) (h' : IsNormalizedBlowupCenterChart F I' w S) (see : ModelBoundsTaylorNorm F I J w) : IsPrincipalSubmodule S (span S (J R₀)) := by
  obtain ⟨-, le, B, d, b, m, -, -, g, e⟩ := s w R₀ C R S h (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI h see) h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hJ
  have sub : ((span R (J R₀) : Submodule R K) : Set K) ⊆ R := mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)
  have hv := toFun_le_of_mem_span h'.2 (b.trans le) p.le
    (H.see K j F _ R _ B ⟨I, hI, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H hI h J).1 see)) g
    (e ▸ mem_span_singleton_self g)
  have JB : J R₀ ⊆ B := fun x hx => by
    obtain ⟨c, τ, t0, -, e⟩ := m
    have e' : B = _ := e
    rw [e']; exact subset_span ⟨x, subset_span hx, 0, by simp [t0]⟩
  have := eq_span_singleton_of_toFun_le h'.2 e hv.1 (subset_span (JB hf)) (ef ▸ p) (ef ▸ hv.2)
  exact ⟨f, le_antisymm (this ▸ span_mono JB) (span_mono (Set.singleton_subset_iff.2 hf))⟩
end IsMonomialBlowupStep

namespace IsMonomialBlowupStep
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsMonomialBlowupStep.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (s : IsMonomialBlowupStep F I J I' V) (C : IsUniqueCenterInTube F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (h : IsNormalizedBlowupCenterChart F I w R) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (h' : IsNormalizedBlowupCenterChart F I' w S) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (ModelBoundsTaylorNorm F I J w ↔ ModelBoundsTaylorNorm F I' J w) :=
  let t := C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H hI hI' h h' (s w R₀ C R S h g h').2.1 g (s.isMonomialSubmodule_span_of_blockChain H hπ C hI h g h'); ⟨t.1, t.2.1⟩
end IsMonomialBlowupStep

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) {L} (s : IsMonomialBlowupStep F I J I' V) (C : IsUniqueCenterInTube F w R₀) (hI : F.IsAdmissibleIdeal F.X I)
    (hJ : F.IsAdmissibleIdeal F.X J) (hI' : F.IsAdmissibleIdeal F.X I') (hL : F.IsAdmissibleIdeal F.X L) (see : ModelBoundsTaylorNorm F I J w) (hJ' : IsNormalizedBlowupCenterChart F J w R)
    (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (L R₀))) : ModelBoundsTaylorNorm F I L w := by
  obtain ⟨R₁, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI
  obtain ⟨S, h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI'
  have r := s.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H hπ C hI hI' h (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI h see) h'
  exact (r.2 L hL).2 (C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H hI' hL h' r.1
    (C.isMonomialSubmodule_span_of_le hJ'.2 h'.2 (C.le_of_isCenterInBlowup hJ') (C.le_of_isPrincipalSubmodule_of_blockChain H hJ hJ' h' (s.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hI hJ h h' see)) hπ m))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.center_le_of_boundsMutually_of_isMonomialBlowupStep (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) {I₁ I₂ A₁ A₂ B₁ B₂ : Desingularization.LogRegularModels.IdealSheaf k K} {U₁ U₂ V₁ V₂} (C : IsUniqueCenterInTube F w R₀)
    (q₁ : F.IsAdmissibleIdeal F.X I₁) (q₂ : F.IsAdmissibleIdeal F.X I₂) (a₁ : F.IsAdmissibleIdeal F.X A₁) (a₂ : F.IsAdmissibleIdeal F.X A₂) (b₁ : F.IsAdmissibleIdeal F.X B₁)
    (b₂ : F.IsAdmissibleIdeal F.X B₂) (s₁ : IsMonomialBlowupStep F I₁ I₂ A₁ U₁) (s₂ : IsMonomialBlowupStep F I₂ I₁ A₂ U₂) (t₁ : IsMonomialBlowupStep F I₁ A₂ B₁ V₁)
    (t₂ : IsMonomialBlowupStep F I₂ A₁ B₂ V₂) (e : BoundsMutually F I₁ I₂ w) {S₁ S₂} (c₁ : IsNormalizedBlowupCenterChart F B₁ w S₁) (c₂ : IsNormalizedBlowupCenterChart F B₂ w S₂) : S₂ ≤ S₁ := by
  obtain ⟨R₁, r₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube q₁
  obtain ⟨R₂, r₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube q₂
  obtain ⟨P₁, p₁, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube a₁
  obtain ⟨P₂, p₂, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube a₂
  have g₁ := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H q₁ r₁ e.1
  have g₂ := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H q₂ r₂ e.2
  have see := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H hπ s₁ C q₁ q₂ a₁ a₂ e.1 r₂ (s₂.isMonomialSubmodule_span_of_blockChain H hπ C q₂ r₂ g₂ p₂)
  have l1 : P₂ ≤ S₁ := C.le_of_isPrincipalSubmodule_of_blockChain H a₂ p₂ c₁ (t₁.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C q₁ a₂ r₁ c₁ see)
  have l2 : R₁ ≤ P₂ := C.le_of_isPrincipalSubmodule_of_blockChain H q₁ r₁ p₂ (s₂.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C q₂ q₁ r₂ p₂ e.2)
  have l3 : R₂ ≤ P₂ := (s₂ w R₀ C _ _ r₂ g₂ p₂).2.1
  have pA : IsPrincipalSubmodule S₁ (span S₁ (A₁ R₀)) := by
    obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := s₁ w R₀ C _ _ r₁ g₁ p₁
    have pI := (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H q₂ r₂).span_of_le (l3.trans l1)
    have := (C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H q₁ b₁ r₁ c₁ (l2.trans l1) g₁ (t₁.isMonomialSubmodule_span_of_blockChain H hπ C q₁ r₁ g₁ c₁)).2.2 I₂ B q₂ m
      (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ q₂ c₁.2 (C.le_of_isCenterInBlowup c₁) pI)
    rw [span_pow, span_mul_span] at eq
    rw [← span_coe_span_of_le (l2.trans l1), eq, span_coe_span_of_le (l2.trans l1), ← span_mul_span, ← span_pow, this]
    exact (((C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H q₁ r₁).span_of_le (l2.trans l1)).pow d).mul pI
  obtain ⟨-, -, B, d, -, m, -, eq, -⟩ := t₂ w R₀ C _ _ r₂ g₂ c₂
  have := (C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H q₂ a₂ r₂ p₂ l3 g₂ (s₂.isMonomialSubmodule_span_of_blockChain H hπ C q₂ r₂ g₂ p₂)).2.2 A₁ B a₁ m
    (C.isMonomialSubmodule_span_of_le r₁.2 p₂.2 (C.le_of_isCenterInBlowup r₁) l2 hπ (s₁.isMonomialSubmodule_span_of_blockChain H hπ C q₁ r₁ g₁ p₁))
  refine C.le_of_isPrincipalSubmodule_of_blockChain H b₂ c₂ c₁ ?_
  rw [span_pow, span_mul_span] at eq
  rw [← span_coe_span_of_le (l3.trans l1), eq, span_coe_span_of_le (l3.trans l1), ← span_mul_span, ← span_pow, ← span_coe_span_of_le l1 B, this, span_coe_span_of_le l1]
  exact (((C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H q₂ r₂).span_of_le (l3.trans l1)).pow d).mul pA

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep_centers_eq_of_boundsMutually (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hπ : IsPrincipalUniformizer F) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {I₁ I₂} (h₁ : c.IsStable F.X I₁) (h₂ : c.IsStable F.X I₂) :
    ∃ B₁ B₂ A₁ A₂ V₁ V₂, c.IsStable F.X B₁ ∧ c.IsStable F.X B₂ ∧ IsMonomialBlowupStep F I₁ A₂ B₁ V₁ ∧ IsMonomialBlowupStep F I₂ A₁ B₂ V₂ ∧
      IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) (goodLocus F I₁) V₁ ∧ IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) (goodLocus F I₂) V₂ ∧
      F.G.IsCoveredByInvariantCharts V₁ ∧ F.G.IsCoveredByInvariantCharts V₂ ∧
      ∀ w ∈ F.tube F.X, BoundsMutually F I₁ I₂ w → ∀ S₁ S₂, IsNormalizedBlowupCenterChart F B₁ w S₁ → IsNormalizedBlowupCenterChart F B₂ w S₂ → S₁ = S₂ := by
  obtain ⟨A₁, U₁, a₁, -, -, s₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₁ h₂
  obtain ⟨A₂, U₂, a₂, -, -, s₂⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₂ h₁
  obtain ⟨B₁, V₁, b₁, l₁, i₁, t₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₁ a₂
  obtain ⟨B₂, V₂, b₂, l₂, i₂, t₂⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H hπ c h₂ a₁
  refine ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, l₁, l₂, i₁, i₂, fun w hw e S₁ S₂ c₁ c₂ => ?_⟩
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw
  exact le_antisymm (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.center_le_of_boundsMutually_of_isMonomialBlowupStep H hπ C h₂.1 h₁.1 a₂.1 a₁.1 b₂.1 b₁.1 s₂ s₁ t₂ t₁ ⟨e.2, e.1⟩ c₂ c₁)
    (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.center_le_of_boundsMutually_of_isMonomialBlowupStep H hπ C h₁.1 h₂.1 a₁.1 a₂.1 b₁.1 b₂.1 s₁ s₂ t₁ t₂ e c₁ c₂)

end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
