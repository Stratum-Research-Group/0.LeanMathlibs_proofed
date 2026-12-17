import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
import Desingularization.FunctorialResolution.BlockChains.Patching.LogBlowupHypotheses
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {w} (hw : w ∈ F.tube F.X) : ∃ R₀, IsUniqueCenterInTube F w R₀ := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨-, -, -, a, b⟩ := H.nv K j F F.X (fun R => (R : Set K)) F.var F.inv
    (fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_singleton_one R).symm⟩)
    (fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.G.one⟩, fun R _ => (spanIn_singleton_one R).symm⟩)
  have := b w ⟨R, hR, c⟩ ⟨w.R, hw.1, rfl, one_mem _⟩
  exact ⟨R, hw, hR, c, fun R₁ h1 c1 => this.unique ⟨a _ h1 (one_mem _), c1⟩ ⟨a _ hR (one_mem _), c⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) {w} (hw : w ∈ F.tube F.X) {I} (hI : F.IsAdmissibleIdeal F.X I) : ∃! S, IsNormalizedBlowupCenterChart F I w S := by
  refine (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.2.2 w hw.2.2 ⟨w.R, hw.1, rfl, ?_⟩
  have : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hI.2.2 _ hw.1 this
  rwa [one_pow, spanIn_eq_self_of_isCoherentIdeal F.inv hI.1 hw.1] at hn

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ : Subalgebra k K}
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {J} (hJ : F.IsAdmissibleIdeal F.X J) :
    (∃ f ∈ J R₀, w.v f = Desingularization.LogRegularModels.idealNorm F.X J w) ∧ 0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ ∀ g ∈ J R₀, w.v g ≤ Desingularization.LogRegularModels.idealNorm F.X J w := by
  obtain ⟨T, t1, t2, ⟨f0, t3, -⟩, e⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.inv hJ.1 C.mem
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image T w.v t1 ⟨f0, t3⟩
  have h1 : ∀ g ∈ J R₀, w.v g ≤ w.v f := fun g hg => (toFun_le_of_mem_span C.cen t2 (w.nonneg f) hm g (by rwa [e] at hg)).2
  have hf' : f ∈ J R₀ := e ▸ subset_span hf
  have : Desingularization.LogRegularModels.idealNorm F.X J w = w.v f := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨R₀, C.mem, C.cen, f, hf', rfl⟩, ?_⟩
    rintro _ ⟨R, a, b, g, hg, rfl⟩
    exact h1 g (C.uniq R a b ▸ hg)
  obtain ⟨g, hg, hp⟩ := H.np K j F J hJ w C.tube R₀ C.mem C.cen
  rw [this]
  exact ⟨⟨f, hf', rfl⟩, hp.trans_le (h1 g hg), h1⟩
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) : IsPrincipalSubmodule S (span S (I R₀)) := by
  obtain ⟨g, hg⟩ := (H.nv K j F F.X I F.var F.inv hI.1 hI.2.1).2.2.1 S h.1
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)] at hg
  exact ⟨g, SetLike.coe_injective hg⟩
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.le_of_isPrincipalSubmodule_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I I' S S'} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (h' : IsNormalizedBlowupCenterChart F I' w S')
    (hp : IsPrincipalSubmodule S' (span S' (I R₀))) : S ≤ S' := by
  obtain ⟨⟨f, hf, e⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hI
  obtain ⟨g, hg⟩ := hp
  exact le_of_mem_normalizedBlowup_of_hasCenter C.uniq h.1 h.2 h'.2 (C.le_of_isCenterInBlowup h') (H.nn K _ _ _ h'.1) (subset_of_isCoherentIdeal F.inv hI.1 C.mem) hf (e ▸ p) hg
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (h : IsNormalizedBlowupCenterChart F I w S)
    (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S) (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (J R₀))) : ModelBoundsTaylorNorm F I J w := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨-, p, hm⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hJ
  have := (H.ms K j F _ S T ⟨I, hI, rfl⟩ h.1 g a).2 w C.tube h.2 _ p.le fun f hf =>
    (toFun_le_of_mem_span h.2 (fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)) p.le hm f (e ▸ subset_span hf)).2
  refine ⟨S, h.1, h.2, ?_⟩
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; exact this
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (J) :
    ModelBoundsTaylorNorm F I J w ↔ GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w S (span S (J R₀) : Submodule S K) (Desingularization.LogRegularModels.idealNorm F.X J w) := by
  rw [← C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h)]
  exact ⟨fun ⟨R, a, b, c⟩ => (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI).unique ⟨a, b⟩ h ▸ c, fun c => ⟨S, h.1, h.2, c⟩⟩
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I J S} (hI : F.IsAdmissibleIdeal F.X I) (h : IsNormalizedBlowupCenterChart F I w S) (s : ModelBoundsTaylorNorm F I J w) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S := ⟨((C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H hI h J).1 s).choose⟩
end IsUniqueCenterInTube
namespace IsUniqueCenterInTube
theorem _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube F w R₀) {I I' R S} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (h : IsNormalizedBlowupCenterChart F I w R)
    (h' : IsNormalizedBlowupCenterChart F I' w S) (le : R ≤ S) (g : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (m : IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (I' R₀))) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ (∀ J, F.IsAdmissibleIdeal F.X J → (ModelBoundsTaylorNorm F I J w ↔ ModelBoundsTaylorNorm F I' J w)) ∧
    ∀ (J : Desingularization.LogRegularModels.IdealSheaf k K) B, F.IsAdmissibleIdeal F.X J → IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) R (span R (J R₀) : Submodule R K) B →
      IsMonomialSubmodule (Desingularization.LogRegularModels.pullback F.X F.π) S (span S (J R₀)) → span S B = span S (J R₀) := by
  obtain ⟨T, a, e⟩ := m
  obtain ⟨g', m, s⟩ := H.ll K j F I I' R S hI hI' h.1 h'.1 (dominates_of_hasCenter_of_le h.2 h'.2 le) g
    ⟨T, a, by rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]; rfl⟩
  have sub : ∀ J, F.IsAdmissibleIdeal F.X J → ((span R (J R₀) : Submodule R K) : Set K) ⊆ R := fun J hJ =>
    mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal F.inv hJ.1 C.mem hx)
  refine ⟨g', fun J hJ => ?_, fun J B hJ hB ⟨T', a', e'⟩ => ?_⟩
  · rw [C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H hI h, C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H hI' h', s w C.tube h'.2 _ (sub J hJ) _ (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hJ).2.1.le, Desingularization.LogRegularModels.spanIn, span_coe_span_of_le le]
  · have := m _ _ (sub J hJ) hB
    rw [Desingularization.LogRegularModels.spanIn, span_coe_span_of_le le, e'] at this
    rw [e']
    exact SetLike.coe_injective ((H.ms K j F _ S T' ⟨I', hI', rfl⟩ h'.1 g' a').1 _ this)
end IsUniqueCenterInTube
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
