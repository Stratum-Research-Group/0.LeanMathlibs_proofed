import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.PowerSeriesModelInduction
import Desingularization.SemistableReduction.PthRootSeries.VirtualCoordinates
import Desingularization.SemistableReduction.PthRootSeries.PowCharPowHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent

theorem existsModelOfKernelCoordinates {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : ExistsSeparatingBasisOfIntermediate k p) (hTh : ThickOfRadicialSubfield k p) (hD0 : ExistsVirtualCoordinates k p) (hVCF : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFV : UniversalPolydiscFiberBaseChangeAndVolume k p) :
    ExistsModelOfKernelCoordinates k p := by
  intro K P _ _ _ _ _ v η hRankOneValuation hThick hη n t j hj S T N c hBig ht hTay hVC
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : IsAlgClosed P := hBig.ac
  have : ExpChar P p := ExpChar.prime (Fact.out)
  refine nonempty_powerSeriesModel_of_succ hFV η hBig t hj S hTay hVC
    (fun M' hq Φ0 hc hcon => exists_isContractiveFiberMap_eq_expand_of_pow_mem η S.M M' N hq Φ0 hc hcon) ?_ ?_
  · intro M' a' hpow
    obtain ⟨Φ0, hΦ0⟩ := exists_virtualCoordinates_of_pow_mem hSep hTh hD0 v η hRankOneValuation hThick hη hBig t ht M' a' hpow
    obtain ⟨y, -, hy, hfib⟩ := exists_separatingBasis_isFiberSystem_of_isVirtualCoordinates hSep hVCF η t ht hRankOneValuation.1 M' a' hpow Φ0 hΦ0
    exact ⟨y, Φ0, hΦ0, hy, hfib⟩
  · obtain ⟨z, -, -, hz⟩ := exists_separatingBasis_isFiberSystem_of_isVirtualCoordinates hSep hVCF η t ht hRankOneValuation.1 S.M S.a S.pow_mem S.Φ S.vc
    exact ⟨z, hz⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
