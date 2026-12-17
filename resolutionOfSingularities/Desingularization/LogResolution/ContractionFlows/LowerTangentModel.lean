import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.TangentModelInduction
import Desingularization.LogResolution.ContractionFlows.VirtualCoordinates
import Desingularization.LogResolution.ContractionFlows.FrobeniusPowerExpansion
import Desingularization.LogResolution.UniformizationStates.FinitePBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ValuationTrivialOnConstants
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

theorem existsLowerTangentModel_of_valuationTrivialOnConstants {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k)
    (hSep : IntermediateFieldHasRelativePBasis k p) (hTh : ThickOfPowMem k p) (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hVCF : VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystemBaseChangeAndVolume k p) :
    ExistsLowerTangentModel k p := by
  intro K P _ _ _ _ _ v G η hv hThick hη hSm n t j hj S T N c hBig ht hTay hVC
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : IsAlgClosed P := hBig.ac
  have : ExpChar P p := ExpChar.prime (Fact.out)
  have hfin : HasFinitePBasis K := ⟨n, t, ht⟩
  have hPF : IsPFiniteValued k v := ⟨hk K v, hfin, hv⟩
  have hThick' : HasBoundedDerivations k v := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thickOfFinitePBasis k K p v hfin hThick
  refine nonempty_tangentModelData_of_succ hFV η hBig hSm t hj S hTay hVC
    (fun M' hq Φ0 hc hcon => exists_isContractingPolydisc_eq_expand η S.M M' N hq Φ0 hc hcon) ?_ ?_
  · intro M' a' hpow
    obtain ⟨Φ0, hΦ0⟩ := exists_isVirtualCoordinates_of_pow_mem hSep hTh hD0 v η hPF hThick' hη hBig t ht M' a' hpow
    obtain ⟨y, -, hy, hfib⟩ := exists_isFiberSystem_of_isVirtualCoordinates hSep hVCF η hSm t ht M' a' hpow Φ0 hΦ0
    exact ⟨y, Φ0, hΦ0, hy, hfib⟩
  · obtain ⟨z, -, -, hz⟩ := exists_isFiberSystem_of_isVirtualCoordinates hSep hVCF η hSm t ht S.M S.a S.pow_mem S.Φ S.vc
    exact ⟨z, hz⟩

end Desingularization.LogResolution.ArtinSchreierFlows
