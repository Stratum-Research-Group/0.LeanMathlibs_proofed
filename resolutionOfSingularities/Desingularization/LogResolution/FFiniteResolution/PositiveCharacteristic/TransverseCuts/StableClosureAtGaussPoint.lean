import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem stableClosureAtGaussPoint_of_gaussPointExistsUnique {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hM : BirationalSubalgebras.ModelProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hStableIdealClosure : GlobalPresentations.StableIdealClosureProperties k) (hGam : BallFamilies.GaussPointProperties k) (hSt : StrictlyStableIdealProperties k) : GaussPointMemClass k := by
  intro A w hw
  have hmod : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hOX : IsOpenIn A.space A.space := ModelProperties.isOpenIn_self A.F.var
  have hwt : w ∈ A.F.tube A.F.X := hw.1
  obtain ⟨⟨η, hη, -⟩, hall⟩ := hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv w hwt
  obtain ⟨hηt, hnorm, -⟩ := hall η hη
  have hstab := (hStableIdealClosure A.K A.j A.F A.F.X A.F.X A.c hmod hOX A.F.inv).2.2.2
  have hinv := (hGam.inv A.c hmod hOX A.F.inv w hwt η hη).1
  refine ⟨η, hη, ⟨⟨hηt, hnorm.trans hw.2⟩, fun J hJ => ?_⟩, hηt.1, hηt.2.1, ?_⟩
  · exact ((hstab J hJ.1).mp hJ w hwt η hη).symm
  · exact (hSt A).2.2.2.2.2.2.1 η.R hηt.1 hinv
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
