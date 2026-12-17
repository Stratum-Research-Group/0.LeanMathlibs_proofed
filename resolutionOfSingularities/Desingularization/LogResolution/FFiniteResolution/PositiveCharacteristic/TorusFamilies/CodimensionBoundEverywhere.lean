import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace OpenInSelf
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X := by
  refine ⟨subset_rfl, ?_⟩
  intro R hR
  obtain ⟨A, hA, _, hRA, hAX⟩ := F.inv R hR
  exact ⟨A, hA, hRA, hAX⟩

end OpenInSelf

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codAll_of_modelProperties (hModel : BirationalSubalgebras.ModelProperties k) (hCR : RankCodimOfCodimLE k) (hRC : CodimLEOfRankCodim k) : CodimLEIffRankEverywhere k := by
  intro A m
  have hM : A.F.IsNormalizedBlowup A.F.X := (hModel.self A.F).1
  have hO : IsOpenIn A.F.X A.F.X := OpenInSelf.isOpenIn_self A.F
  refine ⟨fun hcod z hz => ?_, fun hall w hw => ?_⟩
  · obtain ⟨⟨w, hw, -, hwz⟩, -⟩ := hModel.surj hM hz
    exact hCR A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hcod w hw)
  · obtain ⟨z, hz, hwz⟩ := hw.2.2
    exact hRC A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hall z hz)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
