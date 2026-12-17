import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StrictDecreaseOfCodimension
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
universe u

theorem SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup {k : Type u} [Field k] (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {I J : IdealSheaf k A.K}
    (hIs : A.IsStable I) (hJ : ∀ R ∈ A.space, IsPrincipalAt J R) {R' : Subalgebra k A.K} (hR' : R' ∈ normalizedBlowup A.space I)
    (hloc : BirationalSubalgebras.IsLocalSubalgebra R') : IsPrincipalAt (pullback A.space J) R' := by
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var A.F.var hIs.1.1).2.1.1 R' hR'
  obtain ⟨g, hg⟩ := hJ R₀ hR₀
  refine ⟨g, ?_⟩
  rw [hI.pull_at A.F.var hR₀ hloc hd, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
