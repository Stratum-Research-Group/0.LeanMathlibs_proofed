import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StabilityOfMonomialIdeals
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
universe u

theorem logResolutionOfLogRegularLocus_of_toricResolution {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) (hT : GlobalPresentations.ToricResolution k)
    (hE : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends k) (hC : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k) (hTo : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) :
    LogResolutionOfLogRegularLocus k := by
  intro A I hI
  have hW : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hI.1, rfl⟩
  obtain ⟨oG, iG, -⟩ := H.go A.K A.j A.F _ hW
  rcases ({R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} : BirationalSpace k A.K).eq_empty_or_nonempty with he | hne
  · have no : ∀ R ∈ normalizedBlowup A.space I, ¬ IsLogRegular A.boundaryIdeal R := fun R hR g =>
      (show R ∈ (∅ : BirationalSpace k A.K) from he ▸ ⟨hR, g⟩).elim
    refine ⟨I, hI, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R' _ R hR _ g => (no R hR g).elim,
      fun R hR s => (no R hR (let ⟨C, _⟩ := s; ⟨C⟩)).elim, fun w hw see => ?_⟩
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    exact (no R h.1 (C.isLogRegular_of_modelControlsIdealAt H hI.1 h see)).elim
  obtain ⟨V', ⟨m, hmI, hmM, rfl⟩, sV', incl⟩ := hT A.K A.j A.F _ _ hW oG (fun R h => h.2)
  have si := isStrictlyStable_of_isMonomialIdeal H hC hK A hI (fun R (h : R ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R}) => h.1) hmI hmM
  have co := isCosupportedIn_of_isMonomialIdeal oG hmI hmM
  obtain ⟨I', d, sI', eN, eP⟩ := hE A I _ m hI oG hne si co
  have qM : A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} m :=
    ⟨hmI, (hTo.invIdl_iff A.c.isTor iG hmI).2 (fun R hR => si.2 R hR _ (Or.inl rfl)), co⟩
  obtain ⟨-, eC⟩ := H.cu A.K A.j A.F _ _ m hW oG hne iG qM
  refine ⟨I', sI', ?_, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  · intro R' hR' R hR dRR g
    obtain ⟨⟨w, hw, -, cw⟩, -⟩ := hMo.surj (show A.F.IsNormalizedBlowup (normalizedBlowup A.space I') from ⟨I', sI'.1, rfl⟩) hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s, dm⟩ := hR'
    obtain rfl : R₁ = R := (existsUnique_isCenterInBlowup H hw hI.1).unique ⟨h1, hasCenter_of_dominates cw dm⟩ ⟨hR, hasCenter_of_dominates cw dRR⟩
    have hRV : R₁ ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨h1, g⟩
    exact sV' R' ⟨R₁, hRV, x, eC R₁ hRV ▸ hx, x0, B, eC R₁ hRV ▸ hB, s, dm⟩
  · intro R hR s
    have hRV : R ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨hR, let ⟨C, _⟩ := s; ⟨C⟩⟩
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s', dm⟩ := incl R hRV s
    rw [eN]
    exact ⟨R₁, h1.1, x, (eC R₁ h1).symm ▸ hx, x0, B, (eC R₁ h1).symm ▸ hB, s', dm⟩
  · intro w hw see
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    have g := C.isLogRegular_of_modelControlsIdealAt H hI.1 h see
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    have hS := h'.1
    rw [eN] at hS
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hS
    obtain rfl : R₁ = R := (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨h1, hasCenter_of_dominates h'.2 dm⟩ h
    have hRV : R₁ ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨h1, g⟩
    have eq : span R₁ (I' R₀) = span R₁ (I R₀) ^ d * span R₁ (m R₁) := by
      have := congrArg (span R₁) (eP R₁ hRV)
      rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl, C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span] at this
    have mM : IsMonomialSubmodule A.boundaryIdeal R₁ (span R₁ (m R₁)) :=
      ⟨_, Set.inter_subset_right, SetLike.coe_injective ((spanIn_eq_self iG hmI hRV).trans (hmM R₁ hRV))⟩
    have mono : IsMonomialSubmodule A.boundaryIdeal R₁ (span R₁ (I' R₀)) := by
      rw [eq]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hI.1 h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup H hI.1 h)).pow_mul mM d
    have r := C.isLogRegular_of_le_of_isMonomialSubmodule H hI.1 sI'.1 h h' dm.1 g mono
    have e := seeEachOther_of_seeEquivalent H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2.1
    exact ⟨e.2, e.1⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
