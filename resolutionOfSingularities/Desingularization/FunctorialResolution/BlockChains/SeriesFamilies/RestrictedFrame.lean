import Desingularization.SemistableReduction.SeriesFamilies.RestrictedFrame
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictIdealBoundary
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsRestrictedFrame (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : BirationalAlgebra.GradingProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k)
    (hNI : BirationalAlgebra.NormalizationInvariant k) (hT : HasTorusPresentations k) (hRB : SingularLocusIdeals.NormalizedClosureProperties k) (hCB : SingularLocusIdeals.ConsequencesOfCut k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame k := by
  intro A ξ K' _ _ ρ φ r c hξX hρ hSSt hφ h1 hcut
  obtain ⟨O, -, hOi, hξO, -⟩ := A.F.inv ξ hξX
  have hkeep : PreservesCoeffs A.c.tor.τ (Desingularization.LogRegularModels.nonUnits ξ) := by
    have hk := hSSt ξ hξX A.c.tor (Or.inl rfl)
    have e : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
      ext f
      exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
    rwa [e] at hk
  have hind := iSupIndep_imageGradingPiece_of_sum_eq_zero (residue_eq_zero_of_sum_eq_zero hB hG hT hρ hOi hξO A.c.isTor hkeep)
  have hfr := exists_eq_div_homogeneous_residue hB hG hρ hOi hξO
  refine ⟨{ X := restrictSpace A.space ρ, G := imageGrading A.F.G ξ ρ hρ hind hfr, π := restrictIdeal A.space ρ φ,
            var := (hRB A.space ξ ρ A.F.var hξX hρ).1, inv := ?_, idl := ?_, πinv := ?_, reg := ?_ },
    ?_, rfl, rfl, fun l x => mem_imageGradingPiece_iff⟩
  · intro R' hR'
    obtain ⟨A', S', hc, hi, hs, hsub, -⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.exists_invariant_chart_of_mem_restrictSpace hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', hc, hi, hs, hsub⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨A', S', hc, -, hs, -, hg, -, hne⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.exists_invariant_chart_of_mem_restrictSpace hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hs, hg, hne⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨A', S', hc, hi, hs, -, hg, hh, -⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.exists_invariant_chart_of_mem_restrictSpace hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hi, hs, hg, hh⟩
  · intro R' hR' h1'
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.good_restrictIdeal_of_isCutOutByBoundary hB hI hV hRB hCB A hξX hρ hφ.1 hcut R' hR' h1'
  · intro R' hR'
    exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.isPrincipalAt_restrictIdeal hB hI hV hRB A hξX hρ hφ.1 hφ.2 R' hR'

end Desingularization.SemistableReduction.BallFamilies
