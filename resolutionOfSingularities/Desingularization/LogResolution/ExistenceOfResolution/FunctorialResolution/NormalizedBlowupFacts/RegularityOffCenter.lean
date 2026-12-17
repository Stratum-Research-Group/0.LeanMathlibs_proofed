import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top {S : Scheme.{u}} (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (𝟙 S) (⊤ : S.IdealSheafData) := by
  have hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (𝟙 S) (⊤ : S.IdealSheafData) := by
    refine ⟨?_, fun W g _ => ⟨g, Category.comp_id g, fun h hh => by simpa using hh⟩⟩
    rw [Scheme.IdealSheafData.comap_id]
    intro x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨A, hA⟩, 1, hxA, one_mem _, by simp⟩
  refine ⟨S, 𝟙 S, 𝟙 S, hbl, Category.id_comp _, inferInstance, hS, ⊤, by simp, inferInstance, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_regular_off_center : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupRegularOffCenter.{u} := by
  intro V W _ K ν hν hreg w hw
  let O : V.Opens := K.support.compl
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion O.ι ν K hν
  have hJ : K.comap O.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext x
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact x.2 hx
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
  obtain ⟨q, rfl⟩ : w ∈ Set.range (pullback.fst ν O.ι).base := by
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hw
  have h1 : IsIso ((pullback.fst ν O.ι ≫ ν).stalkMap q) := by
    rw [pullback.condition, Scheme.Hom.stalkMap_comp]
    have a1 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion O.ι)).2
      ((pullback.snd ν O.ι).base q)
    have a2 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (pullback.snd ν O.ι))).2 q
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ a1 a2
  rw [Scheme.Hom.stalkMap_comp] at h1
  have h2 : IsIso (ν.stalkMap ((pullback.fst ν O.ι).base q)) := by
    have a3 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (pullback.fst ν O.ι))).2 q
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ a3 h1
  have : IsRegularLocalRing (V.presheaf.stalk (ν.base ((pullback.fst ν O.ι).base q))) := hreg _
  exact IsRegularLocalRing.of_ringEquiv (asIso (ν.stalkMap ((pullback.fst ν O.ι).base q))).commRingCatIsoToRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
