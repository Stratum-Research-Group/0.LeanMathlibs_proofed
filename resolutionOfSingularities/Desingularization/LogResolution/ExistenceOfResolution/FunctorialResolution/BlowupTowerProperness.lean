import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup {V W : Scheme.{u}} [IsLocallyNoetherian V] {K : V.IdealSheafData} {ν : W ⟶ V}
    (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (hreg : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)) (O : V.Opens)
    (hO : ∀ x ∈ O, x ∉ (K.support : Set V)) : IsIso (ν ∣_ O) := by
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion O.ι ν K hν
  have hJ : K.comap O.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext x
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hO _ x.2 hx
  rw [hJ] at hP
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := fun x => by
    have : IsRegularLocalRing (V.presheaf.stalk (O.ι.base x)) := hreg _
    have : IsRegularLocalRing ((O : Scheme.{u}).presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (asIso (O.ι.stalkMap x)).commRingCatIsoToRingEquiv
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  obtain ⟨B, b, ν', hb, hνb, hfin, -⟩ := hν
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian ν
  have : IsLocallyNoetherian (pullback ν O.ι) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd ν O.ι)
  obtain ⟨θ, hθ, hθi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top hOn)
  have hsnd : IsIso (pullback.snd ν O.ι) := by rw [← hθ, Category.comp_id]; exact hθi
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict] at hsnd
  exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict ν O).hom (ν ∣_ O)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerStepProperIsoOffBoundary.{u} p := by
  intro Tr _ s0 X0 I L Θ D T J K hT j hj
  obtain ⟨-, -, -, hW, hN, -⟩ := hT j hj
  have hcrs := (T.level j).2.crs
  have : LocallyOfFiniteType (T.level j).2.str := hcrs.2.1
  have : IsLocallyNoetherian (T.level j).2.V := LocallyOfFiniteType.isLocallyNoetherian (T.level j).2.str
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup hN hcrs.2.2.2.2.1 _ ?_⟩
  intro x hx hxK
  exact hx (hW.2.1 hxK)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
