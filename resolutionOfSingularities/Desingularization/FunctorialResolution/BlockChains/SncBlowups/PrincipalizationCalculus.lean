import Desingularization.SemistableReduction.SncBlowups.PrincipalizationCalculus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.TaylorNormBounds
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.principalizationCalculus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k := by
  intro A w hw I I' J hI hI' hJ
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
  refine ⟨fun s₁ s₂ => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_trans H C hI hI' hJ s₁ s₂, fun s => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_unitIdeal H C hI s, fun s => ?_,
    fun R h g p => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_of_isPrincipalSubmodule H C hI hJ ⟨h.1, h.2⟩ g ?_, fun R h h' g => ⟨_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_of_isPrincipalSubmodule H C hI hI' ⟨h.1, h.2⟩ g
      (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI'.1 ⟨h'.1, h'.2⟩), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_of_isPrincipalSubmodule H C hI' hI ⟨h'.1, h'.2⟩ g (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI.1 ⟨h.1, h.2⟩)⟩,
    fun R h s => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.exists_mem_monomials_idealNorm_eq H C hI hJ ⟨h.1, h.2⟩ s, ?_, normalizedBlowup_top A.F H.nv⟩
  · obtain ⟨R, hR, c, C', -⟩ := s
    exact ⟨R, ⟨hR, c⟩, ⟨C'⟩⟩
  · obtain ⟨g, hg⟩ := p
    rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup ⟨h.1, h.2⟩)] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  · have so := H.so _ _ A.F A.c
    have := (so.2 _ _ so.1 so.1).2.2 0
    rwa [powIdeal_zero] at this
end Desingularization.SemistableReduction.SingularLocusIdeals
