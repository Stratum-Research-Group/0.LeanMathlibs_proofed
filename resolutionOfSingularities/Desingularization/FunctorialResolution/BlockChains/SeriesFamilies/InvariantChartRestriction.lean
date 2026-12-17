import Desingularization.SemistableReduction.SeriesFamilies.InvariantChartRestriction
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.exists_invariant_chart_of_mem_restrictSpace (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hNI : NormalizationInvariant k) (hRB : NormalizedClosureProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (h1 : (1 : A.K) ∈ φ ξ) {hind : iSupIndep (imageGradingPiece A.F.G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, b ≠ 0 ∧ x = a / b}
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) :
    ∃ A' S', Desingularization.LogRegularModels.IsAffineChart A' ∧ (imageGrading A.F.G ξ ρ hρ hind hfr).IsInvariant A' ∧ R' ∈ Desingularization.LogRegularModels.spec A' ∧ Desingularization.LogRegularModels.spec A' ⊆ restrictSpace A.space ρ ∧
      IsGeneratedOn A' (restrictIdeal A.space ρ φ) S' ∧ (∀ f ∈ S', IsHomogeneous (imageGrading A.F.G ξ ρ hρ hind hfr) f) ∧ ∃ f ∈ S', f ≠ 0 := by
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hOi, hRO, hOX⟩ := A.F.inv R hRX
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hOξ : O ≤ ξ := hOR.trans hRξ
  obtain ⟨-, -, -, hch, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  obtain ⟨hξO, hNc, hspec, hgen⟩ := hch O hOc hOX hOξ
  obtain ⟨S, -, hSg, hSh, -, -⟩ := hI.inv_fin hφ.1.1 hφ.1.2.1 hOc hOi hOX
  refine ⟨_, residueImageSet ρ S, hNc, ?_, (hspec R').2 ⟨hR', R, hRO, hBel⟩, fun R'' h => ((hspec R'').1 h).1,
    hgen φ S hSg, isHomogeneous_of_mem_residueImageSet hSh, exists_ne_zero_mem_residueImageSet hB hρ hξO hSg h1⟩
  apply hNI
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hz
    exact residue_mem_iSup_homogeneous_inf_image hG hOi hOξ f hf
  · exact residueImage_fg ρ hOξ hOc.1
  · exact spansFractionField_residueImage hB hρ hξO

end Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
