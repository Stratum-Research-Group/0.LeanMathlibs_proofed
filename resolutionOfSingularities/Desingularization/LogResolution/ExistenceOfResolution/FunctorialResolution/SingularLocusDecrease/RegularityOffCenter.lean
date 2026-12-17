import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.RegularityOffCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.image_eq_of_support_in_closed_fiber {X V : Scheme.{u}} (p : X ⟶ V) (ξ : V) (I : (pullback p (V.fromSpecStalk ξ)).IdealSheafData)
    (hI : (I.support : Set _) ⊆
      pullback.snd p (V.fromSpecStalk ξ) ⁻¹' {IsLocalRing.closedPoint (V.presheaf.stalk ξ)})
    (q : I.subscheme) : p ((I.subschemeι ≫ pullback.fst p (V.fromSpecStalk ξ)) q) = ξ := by
  have hs : I.subschemeι q ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨q, rfl⟩
  have hcl : pullback.snd p (V.fromSpecStalk ξ) (I.subschemeι q) =
      IsLocalRing.closedPoint (V.presheaf.stalk ξ) := hI hs
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hcl,
    Scheme.fromSpecStalk_closedPoint]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.regular_off_center {X Y : Scheme.{u}} (β : Y ⟶ X) (c : X.IdealSheafData) (hβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong β c) (y : Y)
    (hz : β y ∉ c.support) (hreg : IsRegularLocalRing (X.presheaf.stalk (β y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have hiso := _root_.Desingularization.Blowup.blowupIsIsoOffCenter X Y β c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hβ)
  have hyU : y ∈ β ⁻¹ᵁ c.support.compl := hz
  have hg : IsOpenImmersion ((β ⁻¹ᵁ c.support.compl).ι ≫ β) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion ((β ⁻¹ᵁ c.support.compl).ι ≫ β) ⟨y, hyU⟩
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (β ⁻¹ᵁ c.support.compl).ι ⟨y, hyU⟩
  have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso ((β ⁻¹ᵁ c.support.compl).ι ≫ β) ⟨y, hyU⟩).1 hreg
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (β ⁻¹ᵁ c.support.compl).ι ⟨y, hyU⟩).2 h3

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.regular_of_regular_local_blowup {X V Y B : Scheme.{u}} (p : X ⟶ V) (ξ : V) (β : Y ⟶ X) (c : X.IdealSheafData)
    (hβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong β c) (πB : B ⟶ pullback p (V.fromSpecStalk ξ))
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πB (c.comap (pullback.fst p (V.fromSpecStalk ξ))))
    (hreg : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) (y : Y) (hy : p (β y) = ξ) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have hf1 : Flat (pullback.fst p (V.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback p (V.fromSpecStalk ξ)).flip inferInstance
  have hp1 : IsPreimmersion (pullback.fst p (V.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion)
      (IsPullback.of_hasPullback p (V.fromSpecStalk ξ)).flip inferInstance
  have hQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hβ) (pullback.fst p (V.fromSpecStalk ξ))
  obtain ⟨E, -⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hB)
  obtain ⟨l, hl1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := V.fromSpecStalk ξ) (β y)
    (IsLocalRing.closedPoint (V.presheaf.stalk ξ)) (by rw [hy, Scheme.fromSpecStalk_closedPoint])
  obtain ⟨q, hq1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := β)
    (g := pullback.fst p (V.fromSpecStalk ξ)) y l hl1.symm
  have hf2 : Flat (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) :=
    MorphismProperty.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback β (pullback.fst p (V.fromSpecStalk ξ))).flip hf1
  have hp2 : IsPreimmersion (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion)
      (IsPullback.of_hasPullback β (pullback.fst p (V.fromSpecStalk ξ))).flip hp1
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) q
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion E.hom q
  have hq : IsRegularLocalRing ((pullback β (pullback.fst p (V.fromSpecStalk ξ))).presheaf.stalk q) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso E.hom q).1 (hreg _)
  have h3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) q).2 hq
  rwa [hq1] at h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.RegularityOffCenter
