import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

structure CohenRingData where
  p : ℕ
  [hp : Fact p.Prime]
  Λ : Type u
  [instCommRingΛ : CommRing Λ]
  [dom : IsDomain Λ]
  [dvr : IsDiscreteValuationRing Λ]
  [chz : CharZero Λ]
  κ : Type u
  [instFieldκ : Field κ]
  [chp : CharP κ p]
  red : Λ →+* κ
  e : ℕ
  s : Fin e → Λ
  φ : Λ →+* Λ
  hB : FrobeniusLiftBase Λ p κ red s (Fin.elim0 : Fin 0 → Λ) φ
  ffin : IsFrobeniusFinite p κ

attribute [instance] CohenRingData.hp CohenRingData.instCommRingΛ CohenRingData.dom CohenRingData.dvr CohenRingData.chz CohenRingData.instFieldκ CohenRingData.chp

instance instCoeOutCohenRingDataNat : CoeOut CohenRingData.{u} ℕ := ⟨CohenRingData.p⟩

abbrev baseRing (B : CohenRingData.{u}) : Type u := B.Λ

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
