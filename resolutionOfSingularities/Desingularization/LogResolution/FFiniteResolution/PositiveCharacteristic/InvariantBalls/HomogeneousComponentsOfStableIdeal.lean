import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialQuotientOfStableIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem stableBlowupOrdersMonomials_of_monomialIsQuotientOfStable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) : StableBlowupOrdersMonomials k := by
  intro A B i ι _ v N hc s y S hs hy hS
  classical
  obtain ⟨I, hI, hIz⟩ := HomogeneousComponentsOfStableIdeal.exists_isStable_isPrincipalAt_orders_quotients L Fm C hMonomialIsQuotientOfStable hc hs hy S hS (S ×ˢ S)
    (fun q hq => Finset.mem_product.1 hq)
  refine ⟨I, hI, fun y' hy' hB hd => ?_⟩
  obtain ⟨⟨T, hT, hTf, -, e⟩, hpr⟩ := hIz y' hy' hB hd
  exact ⟨⟨T, hT, hTf, e⟩, fun hp f hf g hg => hpr hp (f, g) (Finset.mem_product.2 ⟨hf, hg⟩)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
