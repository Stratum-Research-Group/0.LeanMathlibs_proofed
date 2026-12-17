import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations
variable (k : Type u) [Field k] (p : ℕ)

def ExistsNormalFormPBasis : Prop := ForallFlatLevel k p fun {_ P _ _ _ _ _ η _ t j hj} _ Y => ∃ tt : Fin (j + 1) → Y.T.K',
  (∀ m, (tt m : P) = η (t (Fin.castLE hj m))) ∧ (∀ m, Y.tay' (tt m) = Y.β' m) ∧
  ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p

end Desingularization.LogResolution.ArtinSchreierFlows
