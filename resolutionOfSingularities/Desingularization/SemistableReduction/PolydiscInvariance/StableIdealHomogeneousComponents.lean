import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeGrading
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem monomialsOrderedByStableBlowup_of_monomialIsQuotientOfStable (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) : MonomialsOrderedByStableBlowup k := by
  intro A B i ι _ v N hc s y S hs hy hS
  classical
  obtain ⟨I, hI, hIz⟩ := StableIdealHomogeneousComponents.exists_isStable_monomial_pullback_ordering_quotients L Fm C hMonomialIsQuotientOfStable hc hs hy S hS (S ×ˢ S)
    (fun q hq => Finset.mem_product.1 hq)
  refine ⟨I, hI, fun y' hy' hB hd => ?_⟩
  obtain ⟨⟨T, hT, hTf, -, e⟩, hpr⟩ := hIz y' hy' hB hd
  exact ⟨⟨T, hT, hTf, e⟩, fun hp f hf g hg => hpr hp (f, g) (Finset.mem_product.2 ⟨hf, hg⟩)⟩

end Desingularization.SemistableReduction.CubeTranslations
