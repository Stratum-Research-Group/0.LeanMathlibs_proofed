import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe w w'

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.LogLift (p : ℕ) {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']
    (C : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.LogChart n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.LogChart n' S') where
  Φ : S →+* S'
  a : Fin n → Fin n' → ℕ
  a_zero : ∀ i l, l ∉ C'.xs → a i l = 0
  u : Fin n → S'
  u_unit : ∀ i, IsUnit (u i)
  hx : ∀ i ∈ C.xs, Φ (C.coord i) = (∏ l, C'.coord l ^ a i l) * u i
  v : S'
  v_unit : IsUnit v
  map_definingElement : Φ (C.definingElement p) = v * C'.definingElement p
  wπ : S'
  wπ_unit : IsUnit wπ
  hπ : Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C'.coord l ^ C'.α l) * wπ
  hb : ∀ a : C'.Λ, ∃ b : C.Λ, Φ (C.baseMap b) = C'.baseMap a

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
