import Desingularization.SemistableReduction.LocalDominatingModels.BallPresentationOfLogRegular
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.MonomialSpans
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RestrictionInRoundSpace
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyLocalSubalgebra
open MvPowerSeries Filter Topology
namespace Desingularization.SemistableReduction.Cubes.BallPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
open Desingularization.SemistableReduction.BallFamilies

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallPresentation.exists_isBallPresentation_of_isLogRegular (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsPureTranscendentalBasis i ![T]) (π : Desingularization.LogRegularModels.IdealSheaf k K) {y : Subalgebra k K} (hgood : Desingularization.LogRegularModels.IsLogRegular π y)
    (hPt : BirationalAlgebra.IsPoint y) (hπ : π y ⊆ y) : ∃ p, IsBallPresentation i π y ![T] T p := by
  have BF := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.taylorBalls_of_familyResults L FC
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (BF.pt π y cy hPt hπ (BallPresentationCoeffsIndependent.exists_mem_ne_zero_of_logCoordinates L.monomialsMemMono hPt hπ cy)).1
  obtain ⟨p'', e'', hb'', -, -⟩ := BF.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  exact ⟨p'', (BF.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩⟩
end
end Desingularization.SemistableReduction.Cubes.BallPresentation
