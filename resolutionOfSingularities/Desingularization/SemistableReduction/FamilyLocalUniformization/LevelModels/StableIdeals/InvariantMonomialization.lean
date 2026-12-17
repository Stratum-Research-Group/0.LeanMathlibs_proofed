import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.SncBlowups.StrictlyStableMonomialIdeal
import Desingularization.SemistableReduction.SncBlowups.StableIdealBelowStratum
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantOpenLevelFrame
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families
universe u

def LogResolutionGoodLocus (kk : Type u) [Field kk] : Prop := ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) I, B.IsStableIdeal I → ∃ I', B.IsStableIdeal I' ∧
  Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup B.space I') (Desingularization.LogRegularModels.normalizedBlowup B.space I) ∧ (∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular B.piIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R') ∧
  (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R → R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I')

def MonomialIdealIsStrictlyStable (kk : Type u) [Field kk] : Prop := ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal I → ∀ (V : Desingularization.LogRegularModels.Model kk B.K),
  Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I) → ∀ m : Desingularization.LogRegularModels.IdealSheaf kk B.K, Desingularization.LogRegularModels.IsCoherentIdeal V m → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal m R) → Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable B.c V m

theorem logResolutionExists_of_invariantMonomialization (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealIsStrictlyStable kk) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogResolutionGoodLocus kk := by
  intro B I hI
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hM := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hTo := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hW : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ⟨I, hI.1, rfl⟩
  have hWv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := (hN.var hX hI.1.1).1
  obtain ⟨oG, iG, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.goodLocusIsOpen kk B.K B.j B.F _ hW
  rcases ({R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I | IsLogRegular B.piIdeal R} : Desingularization.LogRegularModels.Model kk B.K).eq_empty_or_nonempty with he | hne
  · have no : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, ¬ Desingularization.LogRegularModels.IsLogRegular B.piIdeal R := fun R hR g =>
      (show R ∈ (∅ : Desingularization.LogRegularModels.Model kk B.K) from he ▸ ⟨hR, g⟩).elim
    exact ⟨I, hI, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R' _ R hR _ g => (no R hR g).elim,
      fun R hR s => (no R hR (let ⟨C, _⟩ := s; ⟨C⟩)).elim⟩
  obtain ⟨V', ⟨m, hmI, hmM, rfl⟩, sV', incl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution kk B.K B.j B.F _ _ hW oG (fun R h => h.2)
  have si : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable B.c {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I | IsLogRegular B.piIdeal R} m := hS B I hI _ oG m hmI hmM
  have co := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLogResolutionGoodLocus.isCosupportedIn_of_isMonomialIdeal oG hmI hmM
  obtain ⟨I', d, sI', eN, eP⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictlyStableIdealExtends kk p 0 hE B I _ m hI oG hne si co
  have qM : B.F.IsAdmissibleIdeal {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I | IsLogRegular B.piIdeal R} m :=
    ⟨hmI, (hTo.invIdl_iff B.c.isTor iG hmI).2 (fun R hR => si.2 R hR _ (Or.inl rfl)), co⟩
  obtain ⟨-, eC⟩ := hM.closeUp B.K B.j B.F _ _ m hW oG hne iG qM
  have hW' : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I') := (hN.var hX sI'.1.1).1
  refine ⟨I', sI', ?_, ?_, ?_⟩
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  · intro R' hR' R hR dRR g
    have lR' := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB hW' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, x, hx, x0, B', hB', s, dm⟩ := hR'
    obtain rfl : R₁ = R := hV.dom_eq hWv h1 hR lR' dm dRR
    have hRV : R₁ ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I | IsLogRegular B.piIdeal R} := ⟨h1, g⟩
    exact sV' R' ⟨R₁, hRV, x, eC R₁ hRV ▸ hx, x0, B', eC R₁ hRV ▸ hB', s, dm⟩
  · intro R hR s
    have hRV : R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I | IsLogRegular B.piIdeal R} := ⟨hR, let ⟨C, _⟩ := s; ⟨C⟩⟩
    obtain ⟨R₁, h1, x, hx, x0, B', hB', s', dm⟩ := incl R hRV s
    rw [eN]
    exact ⟨R₁, h1.1, x, (eC R₁ h1).symm ▸ hx, x0, B', (eC R₁ h1).symm ▸ hB', s', dm⟩

theorem invariantMonomialization (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealIsStrictlyStable kk := by
  intro B I hI V hVo m hm hmM
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hModel := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hStabilityProperties := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stabilityProperties kk p 0 hE
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv := hN.var hX hI.1.1
  have hW : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ⟨I, hI.1, rfl⟩
  have hinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.2.2.2 B.F.G B.F.inv hI.1.2.1
  have hop : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.normalizedBlowup B.space I) := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hNv.1
  obtain ⟨c'', htor, hsame⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.chainLiftsToBlowupOpen kk p 0 hE) B.c (hModel.self B.F).1
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hX) B.F.inv I (Desingularization.LogRegularModels.normalizedBlowup B.space I) hI hop
  have hs := hStabilityProperties.mono c'' hW hop hinv V m hVo hm hmM
  refine ⟨hm, fun R hR q hq => ?_⟩
  rcases hq with rfl | ⟨m₀, hm₀, hp⟩
  · exact hs.2 R hR _ (Or.inl htor.symm)
  · obtain ⟨m', hm', hmm⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves.exists_mem_of_forall₂_of_mem_left hsame m₀ hm₀
    exact hs.2 R hR q (Or.inr ⟨m', hm', by rw [hmm R (hVo.1 hR)]; exact hp⟩)

theorem logResolutionExists (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogResolutionGoodLocus kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logResolutionExists_of_invariantMonomialization p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantMonomialization p kk)

def ToroidalResolutionOverMonomialLocusOfStableIdeal (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I₂ I₃ Jc : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I₂ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₂ → B.IsStableIdeal I₃ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₃ → Desingularization.LogRegularModels.normalizedBlowup B.space I₃ = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) Jc →
    B.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) Jc →
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) → B.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R) → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal Jc R) →
    ∃ I₄, B.IsStableIdeal I₄ ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₄ ∧ (∀ R₄ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₄, ∃ R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₃, Desingularization.LogRegularModels.Dominates R₄ R₃) ∧
      (∀ R₄ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₄, ∀ R ∈ V, Desingularization.LogRegularModels.Dominates R₄ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R₄) ∧
      ∀ R₄ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₄, ∀ R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₃, Desingularization.LogRegularModels.Dominates R₄ R₃ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R₃ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R₄

def BlowupGoodOverMonomialSnc (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I₂ Jc : Desingularization.LogRegularModels.IdealSheaf kk B.K),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I₂ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₂ → B.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) Jc → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R →
    Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal Jc R → ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) Jc, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular B.piIdeal R'

theorem admissibleIdealToroidalResolution_of_logResolutionExists (kk : Type u) [Field kk] [IsAlgClosed kk] [Desingularization.PerfectBaseField kk] (hL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogResolutionGoodLocus kk) (hGB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupGoodOverMonomialSnc kk) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToroidalResolutionOverMonomialLocusOfStableIdeal kk := by
  intro B φ N E I₂ I₃ Jc V hG hS₂ hI₂ hS₃ hI₃ heq hQ hVo hVinv hVs hVm
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  obtain ⟨I₄, hS₄, hOv, hgood, hkeep⟩ := hL B I₃ hS₃
  have hW₂ : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := (hN.var hX hS₂.1.1).1
  have hW₄ : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I₄) := (hN.var hX hS₄.1.1).1
  refine ⟨I₄, hS₄, ?_, hOv, ?_, ?_⟩
  · intro R hR h1
    obtain ⟨C, α, hC, -⟩ := hG.set.1.loc R hR h1
    exact hkeep R (hI₃ R hR h1) (Desingularization.SemistableReduction.LevelSubrings.isRegularWithNormalCrossings_of_eq (hId.pull_self hX B.F.idl hR) ⟨C, hC⟩)
  · intro R₄ h4 R hR d4
    obtain ⟨R₃, h3, d43⟩ := hOv R₄ h4
    have h3' := h3
    rw [heq] at h3'
    obtain ⟨R₂, h2, -, -, -, -, -, -, d32⟩ := h3'
    obtain rfl : R₂ = R :=
      hV.dom_eq hW₂ h2 (hVo.1 hR) (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB hW₄ h4) (Desingularization.SemistableReduction.LevelSubrings.dominates_trans_of_dominates d43 d32) d4
    exact hgood R₄ h4 R₃ h3 d43
      (hGB B φ N E I₂ Jc hG hS₂ hI₂ hQ R₂ h2 (hVs R₂ hR) (hVm R₂ hR) R₃ (heq ▸ h3) d32)
  · intro R₄ h4 R₃ h3 d43 s
    have k3 := hkeep R₃ h3 s
    obtain rfl : R₄ = R₃ :=
      hV.dom_eq hW₄ h4 k3 (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB hW₄ h4) ⟨le_rfl, subset_rfl⟩ d43
    exact s

theorem goodBlowupExists (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupGoodOverMonomialSnc kk := by
  intro B φ N E I₂ Jc hG hS₂ hI₂ hQ R hR hs hm R' hR' d
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hMonomialIdealProps := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.monomialIdealProperties kk p 0 hE
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var B.F.var hS₂.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv.1
  have hWinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv.2.2.2 B.F.G B.F.inv hS₂.1.2.1
  obtain ⟨F₂, c₂, pp, hπ₂, fx, uv, hX₂, hL₂, -, -, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantOpenIsLevelFrame p kk B φ N E I₂ (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) hG hS₂ hI₂
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hW) hWinv ⟨⊤, hV.top hW⟩
  have hπeq : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, F₂.π R = B.piIdeal R := by
    intro R hR
    rw [hπ₂]
    show Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R
    rw [B.hπ]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    exact (Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R ⟨R₀, hR₀, hd⟩).symm
  have hMF₂ := (hMonomialIdealProps (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₂ c₂ pp hπ₂ fx uv)).2.2.1
  have hQ₂ : F₂.IsAdmissibleIdeal F₂.X Jc := by
    refine ⟨hX₂ ▸ hQ.1, by rw [hL₂.G_eq, hX₂]; exact hQ.2.1, fun R hR => ?_⟩
    have h := hQ.2.2 R (hX₂ ▸ hR)
    rwa [hI.pull_self F₂.var F₂.idl hR, hπeq R (hX₂ ▸ hR)]
  have hR₂ : R ∈ F₂.X := hX₂ ▸ hR
  have hR'₂ : R' ∈ Desingularization.LogRegularModels.normalizedBlowup F₂.X Jc := hX₂ ▸ hR'
  have g := (hMF₂ Jc hQ₂ R hR₂ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_congr (hπeq R hR) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_of_isRegularWithNormalCrossings hs))
    (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_congr (hπeq R hR) rfl hm)).2 R' hR'₂ d
  have e1 : Desingularization.LogRegularModels.pullback F₂.X F₂.π R' = Desingularization.LogRegularModels.spanIn R' {B.ϖ} := by
    rw [hπ₂]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates F₂.X B.ϖ R' ⟨R, hR₂, d⟩
  have e2 : B.piIdeal R' = Desingularization.LogRegularModels.spanIn R' {B.ϖ} := by
    show Desingularization.LogRegularModels.pullback B.F.X B.F.π R' = _
    rw [B.hπ]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R' ⟨R₀, hR₀, Desingularization.SemistableReduction.LevelSubrings.dominates_trans_of_dominates d hd⟩
  exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_congr (e2.trans e1.symm) g

theorem toroidalResolutionOverMonomialLocus_of_isAlgClosed_of_charP (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToroidalResolutionOverMonomialLocusOfStableIdeal kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.admissibleIdealToroidalResolution_of_logResolutionExists kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logResolutionExists p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodBlowupExists p kk)

theorem sncBelowStrataInsert_of_admissibleIdealToroidalResolution (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (hStratumClosureCut : Desingularization.SemistableReduction.LevelSubrings.StratumClosureCut kk) (hToroidalResolution : Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk)
    (hCU : Desingularization.SemistableReduction.LevelSubrings.ClosureUpIsNormalizedBlowup kk) (hLS : Desingularization.SemistableReduction.LevelSubrings.ExistsVerticalResolutionIdeal kk) (hSep : Desingularization.SemistableReduction.LevelSubrings.SeparatingBlowupExists kk) (hSet : Desingularization.SemistableReduction.LevelSubrings.VerticalSettingOnPhiLeClosureLocus kk) (hMC : Desingularization.SemistableReduction.LevelSubrings.ClosureUpMonomialOnClosureLePhiLocus kk) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToroidalResolutionOverMonomialLocusOfStableIdeal kk) :
    Desingularization.SemistableReduction.LevelSubrings.SncBelowStrataInsert kk := by
  intro B φ N E I D ξ r hG hI hIso hstrat hr hD hDh hdeep
  by_cases hcase : ∃ ξ' ∈ D, ξ ≤ ξ'
  · refine ⟨I, hI, hIso, ?_⟩
    intro ξ'' hξ'' R hR hle
    rcases Set.mem_insert_iff.1 hξ'' with h | h
    · rw [h] at hle
      obtain ⟨ξ', h1, h2⟩ := hcase
      exact (hDh ξ' h1).2 R hR (hle.trans h2)
    · exact (hDh ξ'' h).2 R hR hle
  simp only [not_exists, not_and] at hcase
  have hmem : ∀ ξ', ξ' ∈ hD.toFinset.toList ↔ ξ' ∈ D := by intro ξ'; simp
  obtain ⟨I₂, hS⟩ := hSep B φ N E I hD.toFinset.toList ξ r hG hI hIso hstrat
    (fun ξ' h => hDh ξ' ((hmem ξ').1 h)) (fun ξ' h => hcase ξ' ((hmem ξ').1 h))
  obtain ⟨hvert, hsst, -, -, α, hcut⟩ := hStratumClosureCut B φ N E ξ r hG hstrat hr
  obtain ⟨F', c', pp, hπ, fx, uv, hX, hloc, hG', -, -⟩ :=
    hToroidalResolution B φ N E I₂ (Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I hD.toFinset.toList I₂) hG hS.st hS.iso hS.openP.1 hS.openP.2 ⟨ξ, hS.familyProperties⟩
  have hSV := hSet B φ N E I hD.toFinset.toList ξ r I₂ F' c' pp hπ fx uv α hG hI hIso hstrat hr
    (fun ξ' h => (hDh ξ' ((hmem ξ').1 h)).1) (fun ξ' r' h1 h2 => (hmem ξ').2 (hdeep ξ' r' h1 h2)) hS hX hloc hG' hvert hsst hcut
  obtain ⟨J, hJst, -, hJ1, hJsnc, hJmono⟩ := hLS (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) ξ r _ _ _ hSV
  obtain ⟨I₃, hI₃, hI₃iso, hI₃eq, hI₃P⟩ := hCU B φ N E I₂ F' c' hG hS.iso hloc J hJst hJ1
  have hmono := hMC B φ N E I hD.toFinset.toList ξ I₂ F' c' hπ J hG hS hX hloc hJst hJ1 hJmono
  have hQc : B.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J)) := by
    have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
    have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
    have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
    have hM := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
    have hLF := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE
    have hmW : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := ⟨I₂, hS.st.1, rfl⟩
    have hop : Desingularization.LogRegularModels.IsOpenSubspace F'.X (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hloc.op
    have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
    have hinv : B.F.G.IsCoveredByInvariantCharts F'.X := hloc.G_eq ▸ F'.inv
    obtain ⟨-, -, -, hpull, -, -⟩ := hLF B I₂ F' c' hloc
    have hqI : B.F.IsAdmissibleIdeal F'.X J := by
      refine ⟨hJst.1.1, hloc.G_eq ▸ hJst.1.2.1, fun R hR => ?_⟩
      have h := hJst.1.2.2 R hR
      rwa [(hpull R (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB F'.var hR) ⟨R, hR, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.dominates_refl R⟩).1] at h
    have hq : B.F.IsAdmissibleIdeal F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) := (hM.qops hmW hop hqI hqI).2.2.2.1
    exact (hM.closeUp B.K B.j B.F (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) hmW hop hne hinv hq).1
  obtain ⟨I₄, hI₄, hI₄iso, hover, hsncV, hkeep⟩ := hT B φ N E I₂ I₃ (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J))
    (Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I hD.toFinset.toList I₂) hG hS.st hS.iso hI₃ hI₃iso hI₃eq hQc hS.openM.1 hS.openM.2 (fun R h => (hS.fa R h).1) hmono
  refine ⟨I₄, hI₄, hI₄iso, ?_⟩
  intro ξ'' hξ'' R₄ hR₄ hle
  obtain ⟨R₃, hR₃, hd43⟩ := hover R₄ hR₄
  have hR₃' := hR₃
  rw [hI₃eq] at hR₃'
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd32⟩ := hR₃'
  have hd42 := Desingularization.SemistableReduction.LevelSubrings.dominates_trans_of_dominates hd43 hd32
  rcases hS.cover R₂ hR₂ with hP | hM
  · rcases Set.mem_insert_iff.1 hξ'' with h | h
    · rw [h] at hle
      have hR₂F : R₂ ∈ F'.X := by rw [hX]; exact hP
      have hR₃J : R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X J := by rw [hI₃P]; exact ⟨hR₃, R₂, hR₂F, hd32⟩
      have hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) R₃ := hJsnc R₃ hR₃J (le_trans hd43.1 hle)
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd20⟩ := hP.1
      have e1 : Desingularization.LogRegularModels.pullback B.space B.F.π R₃ = Desingularization.LogRegularModels.spanIn R₃ {B.ϖ} := by
        rw [B.hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates _ _ _ ⟨R₀, hR₀, Desingularization.SemistableReduction.LevelSubrings.dominates_trans_of_dominates hd32 hd20⟩
      have e2 : Desingularization.LogRegularModels.pullback F'.X F'.π R₃ = Desingularization.LogRegularModels.spanIn R₃ {B.ϖ} := by
        rw [hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates _ _ _ ⟨R₂, hR₂F, hd32⟩
      exact hkeep R₄ hR₄ R₃ hR₃ hd43 (Desingularization.SemistableReduction.LevelSubrings.isRegularWithNormalCrossings_of_eq (e1.trans e2.symm) hs)
    · exact absurd hP (hS.fb R₂ hR₂ ξ'' ((hmem ξ'').2 h) (le_trans hd42.1 hle))
  · exact hsncV R₄ hR₄ R₂ hM hd42

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
