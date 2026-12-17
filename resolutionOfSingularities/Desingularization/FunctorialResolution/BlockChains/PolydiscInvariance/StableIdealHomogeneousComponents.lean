import Desingularization.SemistableReduction.PolydiscInvariance.StableIdealHomogeneousComponents
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeGrading
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.monomialsOrderedByStableBlowup_of_monomialIsQuotientOfStable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hMonomialIsQuotientOfStable : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialIsQuotientOfStable k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialsOrderedByStableBlowup k := by
  intro A B i ι _ v N hc s y S hs hy hS
  classical
  obtain ⟨I, hI, hIz⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isStable_monomial_pullback_ordering_quotients L Fm C hMonomialIsQuotientOfStable hc hs hy S hS (S ×ˢ S)
    (fun q hq => Finset.mem_product.1 hq)
  refine ⟨I, hI, fun y' hy' hB hd => ?_⟩
  obtain ⟨⟨T, hT, hTf, -, e⟩, hpr⟩ := hIz y' hy' hB hd
  exact ⟨⟨T, hT, hTf, e⟩, fun hp f hf g hg => hpr hp (f, g) (Finset.mem_product.2 ⟨hf, hg⟩)⟩

end Desingularization.SemistableReduction.CubeTranslations
