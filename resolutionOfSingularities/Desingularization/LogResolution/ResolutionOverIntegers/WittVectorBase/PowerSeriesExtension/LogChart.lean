import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts

open NNReal

universe u w

structure IsChartBase (Λ : Type w) [CommRing Λ] : Prop where
  dom : IsDomain Λ
  dvr : IsDiscreteValuationRing Λ
  chz : CharZero Λ
  hw : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.IsWittVectorDVR Λ

structure LogChart (n : ℕ) (S : Type w) [CommRing S] where
  xs : Finset (Fin n)
  Λ : Type w
  [instCommRingBaseRing : CommRing Λ]
  τ : MvPolynomial (Fin n) Λ →+* S
  etale : τ.FormallyEtale
  eft : τ.EssFiniteType
  α : Fin n → ℕ
  α_pos : ∀ i ∈ xs, 1 ≤ α i
  α_zero : ∀ i ∉ xs, α i = 0
  g : S
  good : IsChartBase Λ

attribute [instance] LogChart.instCommRingBaseRing

namespace LogChart

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def coord (C : LogChart n S) (i : Fin n) : S := C.τ (MvPolynomial.X i)

noncomputable def definingElement (p : ℕ) (C : LogChart n S) : S := (p : S) - (∏ i, C.coord i ^ C.α i) * C.g

noncomputable def baseMap (C : LogChart n S) : C.Λ →+* S := C.τ.comp MvPolynomial.C

end LogChart

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
