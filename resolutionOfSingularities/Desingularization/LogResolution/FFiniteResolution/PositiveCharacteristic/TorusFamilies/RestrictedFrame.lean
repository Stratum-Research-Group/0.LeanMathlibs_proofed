import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictIdealLogRegular
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRestrictedFrame_of_properties (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hNI : BirationalSubalgebras.NormalizationInvariant k) (hT : TorusPresentationProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) : ExistsRestrictedFrame k := by
  intro A ξ K' _ _ ρ φ r c hξX hρ hSSt hφ h1 hcut
  obtain ⟨O, -, hOi, hξO, -⟩ := A.F.inv ξ hξX
  have hkeep : Preserves A.c.tor.τ (nonUnitsIn ξ) := by
    have h0 := hSSt ξ hξX A.c.tor (Or.inl rfl)
    have e : closureIdeal ξ ξ = nonUnitsIn ξ := by
      ext f
      exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
    rwa [e] at h0
  have hind := iSupIndep_imageGradingPiece_of_sum_eq_zero (residueMap_eq_zero_of_sum_eq_zero hB hG hT hρ hOi hξO A.c.isTor hkeep)
  have hfr := exists_eq_div_of_mem_iSup_residuePiece hB hG hρ hOi hξO
  refine ⟨{ X := restrictSpace A.space ρ, G := imageGrading A.F.G ξ ρ hρ hind hfr, π := restrictIdeal A.space ρ φ,
            var := (hRB A.space ξ ρ A.F.var hξX hρ).1, inv := ?_, idl := ?_, πinv := ?_, reg := ?_ },
    ?_, rfl, rfl, fun l x => mem_imageGradingPiece⟩
  · intro R' hR'
    obtain ⟨A', S', hc, hi, hs, hsub, -⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', hc, hi, hs, hsub⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨A', S', hc, -, hs, -, hg, -, hne⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hs, hg, hne⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨A', S', hc, hi, hs, -, hg, hh, -⟩ :=
      exists_isAffineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hi, hs, hg, hh⟩
  · intro R' hR' h1'
    exact isLogRegular_restrictIdeal hB hI hV hRB hCB A hξX hρ hφ.1 hcut R' hR' h1'
  · intro R' hR'
    exact isPrincipalAt_restrictIdeal hB hI hV hRB A hξX hρ hφ.1 hφ.2 R' hR'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
