import Desingularization.SemistableReduction.ResidueCharP.Dilatations.FrameResolution
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem starOfGoodLocusModel_of_levelModel_of_stratum (g : RankOneBase kk) (hUp : BlowupDominatesLevelModelWithUniqueCenters g) (hGd : GoodOverLogChartPoints g) (hTw : NormalizedBlowupIsLevelModel g) (hSO : ExistsStratumAbove g) (hCl : ClosureIdealCoherentStable g) (hGU : GoodPointLiftsToGModel g)
    (hNm : NormLtOneIff g) (hPos : NormPosOfStable g) (hSG : StableIdealBoundsUnitAtGoodCenter g) (hPrincipalizationRel : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE)
    (hTubeTopology : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology g.vE) : StarOfGoodLocusModel g := by
  intro A L φs 𝔰 hL hG hs hlg
  obtain ⟨hst, -, hcen⟩ := hUp A L 𝔰 hL hs.mod
  refine ⟨extendedIdeal L 𝔰, hst, ?_⟩
  rintro z hz ⟨R₀, hR₀, hc₀, hg₀⟩
  have h1 : A.IsStableIdeal A.unitIdeal := (hPrincipalizationRel A z hz _ _ _ hst hst hst).2.2.2.2.2.2.1
  have hn1 : normalizedBlowup A.variety A.unitIdeal = A.variety := (hPrincipalizationRel A z hz _ _ _ hst hst hst).2.2.2.2.2.2.2
  have hS₀G : L.restrictSubalgebra R₀ ∈ goodLocus A L φs := (hG.good R₀ hR₀).1 hg₀
  obtain ⟨hR₀N, hg₀', hS₀N, hcd⟩ := hGU A L φs 𝔰 hL hG hs R₀ hR₀ hg₀
  refine ⟨(hPrincipalizationRel A z hz (extendedIdeal L 𝔰) A.unitIdeal A.unitIdeal hst h1 h1).2.2.2.2.1 R₀ ⟨hR₀N, hc₀⟩ ⟨by rw [hn1]; exact hR₀, hc₀⟩ hg₀', ?_⟩
  obtain ⟨S, hS, hcS, hvS, huS, -⟩ := hcen z hz
  have hSS₀ : L.restrictSubalgebra R₀ = S := huS _ hS₀N (hcd z hc₀)
  obtain ⟨ξ, hξ, hle⟩ := hSO A L φs hL hG S (hSS₀ ▸ hS₀G) hvS
  obtain ⟨hop, hcI, hcP, hcSt⟩ := hCl A L φs 𝔰 hL hG hs ξ hξ
  obtain ⟨𝔰', d, hs', -, -, hnorm⟩ := hTw A L 𝔰 hL hs.mod (levelModel A L 𝔰) (closureIdeal ξ) hop hcI hcP hcSt
  obtain ⟨hst', -, -⟩ := hUp A L 𝔰' hL hs'
  have hmodX : A.F.IsAdmissibleBlowup A.variety := (hM.self A.F).1
  letI := A.F.normTopology
  have cont : ContinuousOn (fun u => idealNorm A.variety (extendedIdeal L 𝔰) u ^ d - idealNorm A.variety (extendedIdeal L 𝔰') u) A.F.normalizedTube :=
    ((hTubeTopology.cont hmodX hst.1.1).pow d).sub (hTubeTopology.cont hmodX hst'.1.1)
  obtain ⟨U, hU, hU'⟩ := continuousOn_iff'.1 cont (Set.Ioi 0) isOpen_Ioi
  refine ⟨U, hU, ?_, ?_⟩
  · have hlt : idealNormAt L (closureIdeal ξ) S z < 1 := (hNm A L 𝔰 (closureIdeal ξ) hL hs.mod hcI z hz S hS hcS).2
      (fun f hf => ⟨hf.1, fun hu => (hf.2 hle).2 ⟨hle hu.1, hu.2.1, hle hu.2.2⟩⟩)
    have hpos : 0 < A.idealNorm (extendedIdeal L 𝔰) z ^ d := pow_pos (hPos A _ hst z hz) d
    have hmem : z ∈ (fun u => idealNorm A.variety (extendedIdeal L 𝔰) u ^ d - idealNorm A.variety (extendedIdeal L 𝔰') u) ⁻¹' Set.Ioi 0 ∩ A.F.normalizedTube := by
      refine ⟨?_, hz⟩
      show 0 < A.idealNorm (extendedIdeal L 𝔰) z ^ d - A.idealNorm (extendedIdeal L 𝔰') z
      rw [sub_pos, hnorm z hz S hS hcS]
      exact mul_lt_of_lt_one_right hpos hlt
    rw [hU'] at hmem
    exact hmem.1
  · rintro z' ⟨hz'U, hz'L⟩
    have h' : z' ∈ U ∩ A.F.normalizedTube := ⟨hz'U, hz'L⟩
    rw [← hU'] at h'
    have hlt : 0 < A.idealNorm (extendedIdeal L 𝔰) z' ^ d - A.idealNorm (extendedIdeal L 𝔰') z' := h'.1
    obtain ⟨S', hS', hcS', -, -, hov⟩ := hcen z' hz'L
    rw [sub_pos, hnorm z' hz'L S' hS' hcS'] at hlt
    have hpos : 0 < A.idealNorm (extendedIdeal L 𝔰) z' ^ d := pow_pos (hPos A _ hst z' hz'L) d
    have hn : idealNormAt L (closureIdeal ξ) S' z' < 1 := by
      by_contra hge
      exact absurd hlt (not_lt.2 (le_mul_of_one_le_right hpos.le (not_lt.1 hge)))
    have hsub := (hNm A L 𝔰 (closureIdeal ξ) hL hs.mod hcI z' hz'L S' hS' hcS').1 hn
    have hle' : S' ≤ ξ := by
      by_contra hn'
      have h1' : (1 : L.FormField) ∈ closureIdeal ξ S' := ⟨S'.one_mem, fun h => absurd h hn'⟩
      exact (hsub h1').2 ⟨S'.one_mem, one_ne_zero, by rw [inv_one]; exact S'.one_mem⟩
    obtain ⟨R', ⟨hR', hcR'⟩, -⟩ := hM.centre (⟨extendedIdeal L 𝔰, hst.1, rfl⟩ : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety (extendedIdeal L 𝔰))) hz'L.1
    exact hSG A (extendedIdeal L 𝔰) hst z' hz'L R' ⟨hR', hcR'⟩
      (hGd A L 𝔰 hL hs.mod S' hS' (hlg ξ hξ S' hS' hle') R' hR' (hov R' hR' hcR'))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
