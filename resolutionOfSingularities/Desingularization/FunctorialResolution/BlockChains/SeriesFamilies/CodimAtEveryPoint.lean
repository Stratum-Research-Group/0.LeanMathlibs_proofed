import Desingularization.SemistableReduction.SeriesFamilies.CodimAtEveryPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace CodimensionBounds
variable {k : Type u} [Field k]

end CodimensionBounds

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codIffCodAtEveryPoint_of_codimLEOfCodAt (hModel : BirationalAlgebra.NormalizedBlowupModelProperties k) (hCR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE k) (hRC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint k := by
  intro A m
  have hM : A.F.IsNormalizedBlowupModel A.F.X := (hModel.self A.F).1
  have hO : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := CodimensionBounds.isOpenIn_self A.F
  constructor
  · intro hcod z hz
    obtain ⟨⟨w, hw, -, hwz⟩, -⟩ := hModel.surj hM hz
    exact hCR A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hcod w hw)
  · intro hall w hw
    obtain ⟨z, hz, hwz⟩ := hw.2.2
    exact hRC A.K A.j A.F A.F.X A.F.X A.c A.F.X hM hO A.F.inv (Or.inl rfl) w hw z hz hwz m (hall z hz)

end Desingularization.SemistableReduction.BallFamilies
