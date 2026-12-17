import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericOfAdmissible
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.LocalStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.localStageToStage_comp_proj (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) :
    R.localStageToStage Y y ≫ (R.tower Y).p j = R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y :=
  pullback.condition

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.stageProj_localStageToStage_apply (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (ζ : R.localStage Y y) :
    (R.tower Y).p j (R.localStageToStage Y y ζ) = Y.variety.X.fromSpecStalk y (R.localStageToSpecStalk Y y ζ) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.localStageToStage_comp_proj]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_dense_iso_locus (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : ∃ G : Y.variety.X.Opens, Dense (((R.tower Y).p j ⁻¹ᵁ G) : Set ((R.tower Y).Y j)) ∧
    IsIso ((R.tower Y).p j ∣_ G) := by
  obtain ⟨G, -, -, hall⟩ := R.tower_admissible Y
  exact ⟨G, (hall j).2.2.2.2.2.1, (hall j).2.2.2.2.2.2.1⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.maximal_point_image_mem (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (G : Y.variety.X.Opens)
    (hGd : Dense (((R.tower Y).p j ⁻¹ᵁ G) : Set ((R.tower Y).Y j))) [IsIso ((R.tower Y).p j ∣_ G)]
    (ζ : R.localStage Y y) (hζ : _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint ζ) :
    Y.variety.X.fromSpecStalk y (R.localStageToSpecStalk Y y ζ) ∈ G ∧ _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint (Y.variety.X.fromSpecStalk y (R.localStageToSpecStalk Y y ζ)) := by
  have : Flat (Y.variety.X.fromSpecStalk y) := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk _ _
  have : Flat (R.localStageToStage Y y) := by
    show Flat (pullback.fst ((R.tower Y).p j) (Y.variety.X.fromSpecStalk y))
    infer_instance
  have : IsLocallyNoetherian ((R.tower Y).Y j) := R.isLocallyNoetherian_stage Y j
  have h1 := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_flat (R.localStageToStage Y y) hζ
  have h2 : R.localStageToStage Y y ζ ∈ (R.tower Y).p j ⁻¹ᵁ G :=
    _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_of_isMaximalPoint_of_mem_closure ((R.tower Y).p j ⁻¹ᵁ G).isOpen h1
      (by rw [hGd.closure_eq]; trivial)
  have h3 := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isIso_restrict ((R.tower Y).p j) G h2 h1
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.stageProj_localStageToStage_apply] at h3
  refine ⟨?_, h3⟩
  rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.stageProj_localStageToStage_apply]
  exact h2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.eq_of_isMaximalPoint (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (ζ₁ ζ₂ : R.localStage Y y) (h₁ : _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint ζ₁) (h₂ : _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint ζ₂) :
    ζ₁ = ζ₂ := by
  obtain ⟨G, hGd, hGi⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_dense_iso_locus R Y
  have m₁ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.maximal_point_image_mem R Y y G hGd ζ₁ h₁
  have m₂ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.maximal_point_image_mem R Y y G hGd ζ₂ h₂
  have hpb : IsPullback (R.localStageToStage Y y) (R.localStageToSpecStalk Y y) ((R.tower Y).p j) (Y.variety.X.fromSpecStalk y) :=
    IsPullback.of_hasPullback _ _
  have hiso : IsIso (R.localStageToSpecStalk Y y ∣_ (Y.variety.X.fromSpecStalk y ⁻¹ᵁ G)) :=
    _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isIso_restrict_of_isPullback hpb G
  have mm₁ : R.localStageToSpecStalk Y y ζ₁ ∈ Y.variety.X.fromSpecStalk y ⁻¹ᵁ G := m₁.1
  have mm₂ : R.localStageToSpecStalk Y y ζ₂ ∈ Y.variety.X.fromSpecStalk y ⁻¹ᵁ G := m₂.1
  have k₁ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isIso_restrict (R.localStageToSpecStalk Y y) _ mm₁ h₁
  have k₂ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isIso_restrict (R.localStageToSpecStalk Y y) _ mm₂ h₂
  obtain ⟨hreg, -⟩ := Y.admissible.2.1 y
  have : IsDomain (Y.variety.X.presheaf.stalk y) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  let η : Spec (Y.variety.X.presheaf.stalk y) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  have hη : ∀ x : Spec (Y.variety.X.presheaf.stalk y), η ⤳ x := fun x =>
    (PrimeSpectrum.le_iff_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _) x).mp bot_le
  have e : R.localStageToSpecStalk Y y ζ₁ = R.localStageToSpecStalk Y y ζ₂ := by
    rw [← k₁ η (hη _), ← k₂ η (hη _)]
  let H := (R.localStageToSpecStalk Y y ∣_ (Y.variety.X.fromSpecStalk y ⁻¹ᵁ G)).homeomorph
  have nn₁ : ζ₁ ∈ R.localStageToSpecStalk Y y ⁻¹ᵁ (Y.variety.X.fromSpecStalk y ⁻¹ᵁ G) := mm₁
  have nn₂ : ζ₂ ∈ R.localStageToSpecStalk Y y ⁻¹ᵁ (Y.variety.X.fromSpecStalk y ⁻¹ᵁ G) := mm₂
  have a₁ : H ⟨ζ₁, nn₁⟩ = ⟨_, mm₁⟩ := Subtype.ext (morphismRestrict_base_coe _ _ ⟨ζ₁, nn₁⟩)
  have a₂ : H ⟨ζ₂, nn₂⟩ = ⟨_, mm₂⟩ := Subtype.ext (morphismRestrict_base_coe _ _ ⟨ζ₂, nn₂⟩)
  have hH : H ⟨ζ₁, nn₁⟩ = H ⟨ζ₂, nn₂⟩ := by
    rw [a₁, a₂]; exact Subtype.ext e
  exact congrArg Subtype.val (H.injective hH)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isIntegral_localStage (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) [Nonempty (R.localStage Y y)] : IsIntegral (R.localStage Y y) := by
  have hNR := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R Y y
  have : IsReduced (R.localStage Y y) := hNR.2
  obtain ⟨g, -, hgc⟩ := _root_.Desingularization.FunctorialResolution.GenericPoints.exists_generic_point_specializes (Classical.arbitrary (R.localStage Y y))
  have hg : _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint g := fun z hz => _root_.Desingularization.FunctorialResolution.GenericPoints.eq_of_specializes_generic hgc hz
  have hcl : closure ({g} : Set (R.localStage Y y)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨g', hg'z, hg'c⟩ := _root_.Desingularization.FunctorialResolution.GenericPoints.exists_generic_point_specializes z
    have hg' : _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint g' := fun z hz => _root_.Desingularization.FunctorialResolution.GenericPoints.eq_of_specializes_generic hg'c hz
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.eq_of_isMaximalPoint R Y y g' g hg' hg] at hg'z
    exact specializes_iff_mem_closure.mp hg'z
  have : IrreducibleSpace (R.localStage Y y) :=
    (irreducibleSpace_def _).mpr (by rw [Set.top_eq_univ, ← hcl]; exact isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.LocalStages
