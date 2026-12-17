import Desingularization.SemistableReduction.SncBlowups.LogResolutionGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StrictlyStableMonomialIdeal
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Submodule Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLogResolutionGoodLocus
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsLogResolutionGoodLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hT : BallPresentations.ToricResolution k)
    (hE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hTo : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k := by
  intro A I hI
  have hW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I) := ⟨I, hI.1, rfl⟩
  obtain ⟨oG, iG, -⟩ := H.go A.K A.j A.F _ hW
  rcases ({R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I | IsLogRegular A.uniformizerIdeal R} : Desingularization.LogRegularModels.Model k A.K).eq_empty_or_nonempty with he | hne
  · have no : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, ¬ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R := fun R hR g =>
      (show R ∈ (∅ : Desingularization.LogRegularModels.Model k A.K) from he ▸ ⟨hR, g⟩).elim
    refine ⟨I, hI, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R' _ R hR _ g => (no R hR g).elim,
      fun R hR s => (no R hR (let ⟨C, _⟩ := s; ⟨C⟩)).elim, fun w hw see => ?_⟩
    obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
    exact (no R h.1 (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 h see)).elim
  obtain ⟨V', ⟨m, hmI, hmM, rfl⟩, sV', incl⟩ := hT A.K A.j A.F _ _ hW oG (fun R h => h.2)
  have si := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus.isStrictlyStable_of_isMonomialIdeal H hC hK A hI (by intro R h; exact h.1) hmI hmM
  have co := isCosupportedIn_of_isMonomialIdeal oG hmI hmM
  obtain ⟨I', d, sI', eN, eP⟩ := hE A I _ m hI oG hne si co
  have qM : A.F.IsAdmissibleIdeal {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I | IsLogRegular A.uniformizerIdeal R} m :=
    ⟨hmI, (hTo.invIdl_iff A.c.isTor iG hmI).2 (fun R hR => si.2 R hR _ (Or.inl rfl)), co⟩
  obtain ⟨-, eC⟩ := H.cu A.K A.j A.F _ _ m hW oG hne iG qM
  refine ⟨I', sI', ?_, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  · intro R' hR' R hR dRR g
    obtain ⟨⟨w, hw, -, cw⟩, -⟩ := hMo.surj (show A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I') from ⟨I', sI'.1, rfl⟩) hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s, dm⟩ := hR'
    obtain rfl : R₁ = R := (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H hw hI.1).unique ⟨h1, hasCenter_of_dominates cw dm⟩ ⟨hR, hasCenter_of_dominates cw dRR⟩
    have hRV : R₁ ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I | IsLogRegular A.uniformizerIdeal R} := ⟨h1, g⟩
    exact sV' R' ⟨R₁, hRV, x, eC R₁ hRV ▸ hx, x0, B, eC R₁ hRV ▸ hB, s, dm⟩
  · intro R hR s
    have hRV : R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I | IsLogRegular A.uniformizerIdeal R} := ⟨hR, let ⟨C, _⟩ := s; ⟨C⟩⟩
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s', dm⟩ := incl R hRV s
    rw [eN]
    exact ⟨R₁, h1.1, x, (eC R₁ h1).symm ▸ hx, x0, B, (eC R₁ h1).symm ▸ hB, s', dm⟩
  · intro w hw see
    obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
    have g := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 h see
    obtain ⟨S, h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube sI'.1
    have hS := h'.1
    rw [eN] at hS
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hS
    obtain rfl : R₁ = R := (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨h1, hasCenter_of_dominates h'.2 dm⟩ h
    have hRV : R₁ ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I | IsLogRegular A.uniformizerIdeal R} := ⟨h1, g⟩
    have eq : span R₁ (I' R₀) = span R₁ (I R₀) ^ d * span R₁ (m R₁) := by
      have := congrArg (span R₁) (eP R₁ hRV)
      rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl, C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span] at this
    have mM : IsMonomialSubmodule A.uniformizerIdeal R₁ (span R₁ (m R₁)) :=
      ⟨_, Set.inter_subset_right, SetLike.coe_injective ((spanIn_eq_self_of_isCoherentIdeal iG hmI hRV).trans (hmM R₁ hRV))⟩
    have mono : IsMonomialSubmodule A.uniformizerIdeal R₁ (span R₁ (I' R₀)) := by
      rw [eq]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hI.1 h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup_of_blockChain H hI.1 h)).pow_mul mM d
    have r := C.isLogRegular_of_le_of_isMonomialSubmodule_of_blockChain H hI.1 sI'.1 h h' dm.1 g mono
    have e := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsMutually_of_boundsSameQIdeals H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2.1
    exact ⟨e.2, e.1⟩
end Desingularization.SemistableReduction.SingularLocusIdeals
