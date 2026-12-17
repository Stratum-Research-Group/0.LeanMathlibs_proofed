import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

structure CohenPowerSeriesBase where
  p : ℕ
  [hp : Fact p.Prime]
  O : Type u
  [instCommRingCohenRing : CommRing O]
  [dom : IsDomain O]
  [dvr : IsDiscreteValuationRing O]
  κ : Type u
  [instFieldResidueField : Field κ]
  [chp : CharP κ p]
  hO : IsCohenRing p κ O
  m0 : ℕ
  red : MvPowerSeries (Fin m0) O →+* κ
  e : ℕ
  s : Fin e → MvPowerSeries (Fin m0) O
  φ : MvPowerSeries (Fin m0) O →+* MvPowerSeries (Fin m0) O
  hB : FrobeniusLiftBase (MvPowerSeries (Fin m0) O) p κ red s (fun i => MvPowerSeries.X i) φ
  ffin : IsFrobeniusFinite p κ

attribute [instance] CohenPowerSeriesBase.hp CohenPowerSeriesBase.instCommRingCohenRing CohenPowerSeriesBase.dom CohenPowerSeriesBase.dvr CohenPowerSeriesBase.instFieldResidueField CohenPowerSeriesBase.chp

instance instCoeOutCohenPowerSeriesBaseNat : CoeOut CohenPowerSeriesBase.{u} ℕ := ⟨CohenPowerSeriesBase.p⟩

abbrev PowerSeriesBaseRing (B : CohenPowerSeriesBase.{u}) : Type u := MvPowerSeries (Fin B.m0) B.O

noncomputable abbrev CohenPowerSeriesBase.parameters (B : CohenPowerSeriesBase.{u}) : Fin B.m0 → PowerSeriesBaseRing.{u} B := fun i => MvPowerSeries.X i

instance CohenPowerSeriesBase.instCharZeroPowerSeriesBaseRing (B : CohenPowerSeriesBase.{u}) : CharZero (PowerSeriesBaseRing.{u} B) := B.hB.charZero

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
