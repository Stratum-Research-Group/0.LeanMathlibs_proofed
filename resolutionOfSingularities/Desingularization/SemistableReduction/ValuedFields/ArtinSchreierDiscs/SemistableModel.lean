import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ExistenceOfSemistableModel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CompatibleSeparableBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution

theorem semistableModel_exists {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : SeparableIntermediate k p) (hTh : ThickSubset k p) (hD0 : InitialDatum k p) (hVCF : valuationCompatibleFiber k p) (hFV : fiberVolume k p) :
    ExistsModification k p := by
  intro K P _ _ _ _ _ v η hValuedFunctionField hThick hη n t j hj S T N c hBig ht hTay hVC
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : IsAlgClosed P := hBig.ac
  have : ExpChar P p := ExpChar.prime (Fact.out)
  exact exists_semistableModel hFV η hBig t hj S hTay hVC
    (fun M' hq Φ0 hc hcon => root_map η S.M M' N hq Φ0 hc hcon)
    (fun M' a' hpow => by
      obtain ⟨Φ0, hΦ0⟩ := isCompatible_of_subset hSep hTh hD0 v η hValuedFunctionField hThick hη hBig t ht M' a' hpow
      obtain ⟨y, -, hy, hfib⟩ := fiber_of_isCompatible hSep hVCF η t ht hValuedFunctionField.1 M' a' hpow Φ0 hΦ0
      exact ⟨y, Φ0, hΦ0, hy, hfib⟩)
    (by
      obtain ⟨z, -, -, hz⟩ := fiber_of_isCompatible hSep hVCF η t ht hValuedFunctionField.1 S.M S.a S.pow_mem S.Φ S.vc
      exact ⟨z, hz⟩)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
