import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def MonomialValuationBound : Prop := ∀ (A : LocalizedFrame k), A.HasCodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ R,
  IsCenterOnBlowup A.F s w R → IsLogRegular A.boundaryIdeal R → ∀ MI : IdealSheaf k A.K, A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI →
  (∀ R' ∈ {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R}, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal A.boundaryIdeal (pullback A.space J) MI R' ∧ IsMonomialIdeal A.boundaryIdeal MI R') →
  ∀ μ ∈ MI R ∩ monomials A.boundaryIdeal R, w.v μ ≤ A.idealNorm J w

def MonomialMemIntegralClosure : Prop := ∀ (A : LocalizedFrame k), A.HasCodimLE 0 → ∀ I J, A.IsStable I → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ z,
  IsCenterOnBlowup A.F I w z → IsLogRegular A.boundaryIdeal z → ∀ μ ∈ monomials A.boundaryIdeal z, (∀ f ∈ pullback A.space J z, f / μ ∈ z) →
  HasTaylorFamily A.boundaryIdeal z (fun _ τ => (1 : A.K) ∈ spanIn z {g | ∃ f ∈ pullback A.space J z, ∃ d, g = coeff d (τ f) / μ}) →
  μ ∈ integralClosureIdeal z (pullback A.space J z)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
