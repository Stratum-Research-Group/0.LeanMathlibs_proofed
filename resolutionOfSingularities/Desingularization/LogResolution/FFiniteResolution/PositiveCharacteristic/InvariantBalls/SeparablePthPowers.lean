import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLawSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim_of_isPureTranscendentalBy (i : K →ₐ[k] K') {ι σ : Type} (v : ι → K') (x : σ → K) (hv : IsPureTranscendentalBy i v) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) v) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.top_of_adjoin_eq_top i hs hv.2 (fun _ ⟨a, ha⟩ => ⟨Sum.inl a, by rw [← ha]; rfl⟩) (fun _ ⟨a, ha⟩ => ⟨Sum.inr a, ha⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
