import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.IsomorphismOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.LocalBlowupData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.ChartRanges
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.mem_basicOpen_specSectionHom_iff {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : X ⟶ Spec (CommRingCat.of R))
    (O : X.Opens) (x : X) (hx : x ∈ O) (r : R) :
    x ∈ X.basicOpen (_root_.Desingularization.Blowup.sectionsRingHom ρ O r) ↔ r ∉ (ρ.base x).asIdeal := by
  have h1 : X.basicOpen (_root_.Desingularization.Blowup.sectionsRingHom ρ O r) = O ⊓ ρ ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
    rw [_root_.Desingularization.Blowup.sectionsRingHom_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
      ← Scheme.preimage_basicOpen, basicOpen_eq_of_affine]
  rw [h1]
  simp only [TopologicalSpace.Opens.mem_inf, hx, true_and]
  exact Iff.rfl

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.isIso_restrict_chart (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g d J O) {a : ι} (ha : a ∈ s) :
    IsIso (D.toAffineBlowup ∣_ (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange) := by
  have hV : (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange = _root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha) ''ᵁ ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange _).symm
  have : IsAffine (D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange).toScheme := by
    show IsAffineOpen (D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange)
    rw [hV, D.preimage_chart_eq ha]
    exact D.isAffineOpen a ha
  have : IsAffine ((_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange).toScheme :=
    isAffineOpen_opensRange _
  have : IsIso (D.toAffineBlowup ∣_ (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange).appTop := by
    rw [morphismRestrict_appTop]
    have key : ∀ W' : (_root_.Desingularization.Blowup.affineBlowup J).Opens, W' = _root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha) ''ᵁ ⊤ →
        IsIso (D.toAffineBlowup.app W') := by
      rintro W' rfl; exact D.isIso_app_chart ha
    have := key (((_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange).ι ''ᵁ ⊤) (by
      rw [Scheme.Opens.ι_image_top]; exact hV)
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
    rw [eqToHom_op]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.isIso_map_eqToHom _ _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.isIso_of_isAffine_of_isIso_app_top _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.opensRange_chart_subset_range (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g d J O) {a : ι} (ha : a ∈ s) :
    ((_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange : Set (_root_.Desingularization.Blowup.affineBlowup J)) ⊆ Set.range D.toAffineBlowup.base := by
  intro b hb
  have := D.isIso_restrict_chart ha
  set U := (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha)).opensRange with hU
  let b' : U.toScheme := ⟨b, hb⟩
  refine ⟨(D.toAffineBlowup ⁻¹ᵁ U).ι.base ((inv (D.toAffineBlowup ∣_ U)).base b'), ?_⟩
  have e1 : D.toAffineBlowup.base ((D.toAffineBlowup ⁻¹ᵁ U).ι.base ((inv (D.toAffineBlowup ∣_ U)).base b')) =
      U.ι.base ((D.toAffineBlowup ∣_ U).base ((inv (D.toAffineBlowup ∣_ U)).base b')) := by
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
  have e2 : (D.toAffineBlowup ∣_ U).base ((inv (D.toAffineBlowup ∣_ U)).base b') = b' := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  rw [e1, e2]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.range_subset_iSup_opensRange (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g d J O) :
    Set.range D.toAffineBlowup.base ⊆ ((⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal a.2)).opensRange :
      (_root_.Desingularization.Blowup.affineBlowup J).Opens) : Set (_root_.Desingularization.Blowup.affineBlowup J)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha, hx⟩ := D.exists_mem_cover x
  have h := D.le_preimage_chart ha hx
  rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
  refine ⟨⟨a, ha⟩, ?_⟩
  have : D.toAffineBlowup.base x ∈ _root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal ha) ''ᵁ ⊤ := h
  rwa [Scheme.Hom.image_top_eq_opensRange] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.iSup_opensRange_eq_range (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g d J O) :
    ((⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal a.2)).opensRange :
      (_root_.Desingularization.Blowup.affineBlowup J).Opens) : Set (_root_.Desingularization.Blowup.affineBlowup J)) = Set.range D.toAffineBlowup.base := by
  refine le_antisymm ?_ D.range_subset_iSup_opensRange
  intro b hb
  rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup] at hb
  obtain ⟨⟨a, ha⟩, hb⟩ := hb
  exact D.opensRange_chart_subset_range ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.isClosed_range_toAffineBlowup [IsNoetherianRing R] [UniversallyClosed ρ] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g d J O) :
    IsClosed (Set.range D.toAffineBlowup.base) := by
  have := _root_.Desingularization.Blowup.isProper_affineBlowup_toSpec J
  have : UniversallyClosed (D.toAffineBlowup ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) := by rw [D.toAffineBlowup_comp_toSpec]; infer_instance
  have : UniversallyClosed D.toAffineBlowup := UniversallyClosed.of_comp_of_isSeparated _ (_root_.Desingularization.Blowup.AffineBlowup.toSpec J)
  simpa using D.toAffineBlowup.isClosedMap.isClosed_range

end

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.ChartRanges
