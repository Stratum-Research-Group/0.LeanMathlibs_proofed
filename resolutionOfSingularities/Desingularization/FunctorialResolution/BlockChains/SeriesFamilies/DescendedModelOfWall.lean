import Desingularization.SemistableReduction.SeriesFamilies.DescendedModelOfWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealDefs
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsDescendedModelOfWall_of_weightZeroIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCG : ClosureExtensionProperties k) (hQU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotientLiesOverOpen k)
    (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealIsCoherent k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealKept k) (h3 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealCosupported k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WallQuotientMemBlowupWeightZero k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsDescendedModelOfWall k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, hq⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hrI := h1 A B i μ N M a b Ξ hc hM ha hb hΞ
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ, ⟨hrI, h2 A B i μ N M a b Ξ hc hM ha hb hΞ⟩,
    h3 A B i μ N M a b Ξ hc hM ha hb hΞ, ?_⟩
  intro R' hR'
  obtain ⟨R₀, hR₀, hdom⟩ := hq R' hR'
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hsI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) := hs.1.1
  have hWv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) := (hN.var hXv hsI).1
  have hUv : Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) := hV.openVar A.K _ _ hWv hUo ⟨R₀, hR₀⟩
  obtain ⟨hJ, hJeq, -⟩ := hCG hWv hUv hrI
  have hUU : Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) := ⟨subset_rfl, fun R hR => hUo.2 R hR⟩
  have hsp := (hI.at_pt hUU hrI hR₀).2.1
  obtain ⟨s, hsm, hs0, hspec⟩ := h4 A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdom
  have hJR : Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ) R₀ =
      Desingularization.LogRegularModels.spanIn R₀ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀) := by rw [hJeq R₀ hR₀, hsp]
  exact ((hN.at_pt hWv hJ (hUo.1 hR₀) hJR).mpr ⟨s, hsm, hs0, hspec⟩).1

end Desingularization.SemistableReduction.BallFamilies
