import Desingularization.SemistableReduction.GoodModels.KummerBaseChange
import Desingularization.SemistableReductionOfLogResolution
import Desingularization.BlowupFlatBaseChange
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem blowupBaseChange_of_blowupFlatBaseChange (h : Desingularization.ResidueCharZero.BlowupFlatBaseChange.{u}) : IsBlowupFlatBaseChange.{u} := by
  intro O _ O' _ _ hfl X W f π J hπ
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 hfl)
  exact h (Spec (CommRingCat.of O)) (Spec (CommRingCat.of O')) X W f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) π J hπ

theorem blowupBaseChange : IsBlowupFlatBaseChange.{u} := blowupBaseChange_of_blowupFlatBaseChange Desingularization.ResidueCharZero.blowupFlatBaseChange

theorem flat_over_dvr : FlatOfUniformizerNeZero.{u} := by
  intro O _ _ _ O' _ _ _ ϖ hϖ h0
  have hinj : Function.Injective (algebraMap O O') := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hker : (RingHom.ker (algebraMap O O')).IsPrime := RingHom.ker_isPrime _
    have hkb : RingHom.ker (algebraMap O O') ≠ ⊥ := fun hb => hne (by
      have : a ∈ RingHom.ker (algebraMap O O') := ha
      rw [hb] at this; exact this)
    have hmax := hker.isMaximal hkb
    have hm : ϖ ∈ RingHom.ker (algebraMap O O') := by
      rw [IsLocalRing.eq_maximalIdeal hmax]
      exact (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
    exact h0 hm
  have : Module.IsTorsionFree O O' := (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  infer_instance

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

