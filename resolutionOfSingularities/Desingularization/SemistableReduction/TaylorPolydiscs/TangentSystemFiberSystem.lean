import Desingularization.SemistableReduction.TaylorPolydiscs.VirtualCoordinatesOfFiberSystem
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem tangentSystemIsFiberSystem {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] : VirtualCoordinatesAreUniversalPolydiscFibers k p := by
  intro L P _ _ _ _ _ n η Φ hVC
  exact ⟨fun t ht => UniversalPolydiscFibers.isUniversalPolydiscFiber_bot_of_isVirtualCoordinates hVC t (Set.range t) Set.subset_union_right ht.2,
    fun j b y hrel hb => UniversalPolydiscFibers.exists_restrictFiber_isUniversalPolydiscFiber hVC j b y hrel hb⟩

theorem fiberSystemBaseChangeVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] : UniversalPolydiscFiberBaseChangeAndVolume k p := by
  intro L P _ _ _ _ _ m B y η Ψ _ hrel hfib
  refine ⟨fun Q _ _ _ i hi => UniversalPolydiscFibers.exists_map_isUniversalPolydiscFiber hfib Q i hi,
    fun y' hy' => UniversalPolydiscFibers.isUniversalPolydiscFiber_of_isSeparatingTranscendenceBasisOver hfib hy',
    fun Ψ' hc => UniversalPolydiscFibers.norm_jacobianAtOrigin_le_of_isContractivePolydiscMap hfib Ψ' hc,
    fun hB Φ hVC => ?_⟩
  subst hB
  exact UniversalPolydiscFibers.isVirtualCoordinates_of_isFiberSystem_bot hfib hrel Φ hVC

end Desingularization.SemistableReduction.UniversalPolydiscs
