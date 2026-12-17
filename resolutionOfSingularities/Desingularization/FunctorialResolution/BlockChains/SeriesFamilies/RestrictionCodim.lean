import Desingularization.SemistableReduction.SeriesFamilies.RestrictionCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.ClosureRestrictionCodim
open scoped BigOperators

namespace Desingularization.SemistableReduction.BallFamilies

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies.RatioIndependence

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfRestriction (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hSnc : SingularLocusIdeals.SncLogCoordProperties k) (hRB : SingularLocusIdeals.NormalizedClosureProperties k) (hCB : SingularLocusIdeals.ConsequencesOfCut k) (hCA : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint k)
    (hRC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt k) (hWR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionWordsReduce k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k := by
  intro A K' _ _ F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod w hw
  obtain ⟨z', hz', hwz⟩ := hw.2.2
  have hcodz := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.codimLEAt_of_isRestrictionToClosure hB hV hM hC hSA hSnc hRB hCB hCA hWR A K' F' c' ξ ρ φ r c m hRes hpp hφ hCut h1
    hcod z' hz'
  exact hRC K' A.j F' F'.X F'.X c' F'.X (hM.self F').1 (isOpenIn_self F') F'.inv (Or.inl rfl) w hw z' hz' hwz m
    hcodz

end Desingularization.SemistableReduction.BallFamilies
