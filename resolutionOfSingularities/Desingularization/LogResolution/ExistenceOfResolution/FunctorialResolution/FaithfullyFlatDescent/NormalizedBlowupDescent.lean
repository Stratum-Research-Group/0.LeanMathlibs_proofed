import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.normalized_blowup_descends_of_finite_descends (hFD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescends.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescends.{u} := by
  intro X X' W W' _ π π' g h I sq hsm hsu hqc hW hN'
  have hEC' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I.comap h).comap π') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isLocallyPrincipal_comap_of_isNormalizedBlowup hN'
  obtain ⟨B1, b1, ν1, hb1, hνb1, hfin1, -, U1, hU1d, hU1i, hU1d'⟩ := hN'
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X I
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I := hb
  have hbf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' B b I h hb
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso hbf hb1
  have hsqB : IsPullback (e.hom ≫ pullback.fst b h) b1 b h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback b h b1 e he
  set fB : B1 ⟶ B := e.hom ≫ pullback.fst b h with hfB
  have hfBs : Smooth fB := MorphismProperty.of_isPullback (P := @Smooth) hsqB.flip hsm
  have hfBu : Surjective fB := MorphismProperty.of_isPullback (P := @Surjective) hsqB.flip hsu
  have hfBq : QuasiCompact fB := MorphismProperty.of_isPullback (P := @QuasiCompact) hsqB.flip hqc
  have hgs : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) sq.flip hsm
  have hgu : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsu
  have hgq : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip hqc
  have hEW' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (g ≫ π)) := by
    rw [sq.w, Scheme.IdealSheafData.comap_comp]
    exact hEC'
  have hEZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.locally_principal_descends _ _ g _ inferInstance hgu hgq ?_
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hEW'
  obtain ⟨c, hc, -⟩ := hb.2 W π hEZ
  have hgc : g ≫ c = ν1 ≫ fB := by
    obtain ⟨k, -, hk⟩ := hb.2 W' (g ≫ π) hEW'
    refine (hk _ (by show (g ≫ c) ≫ b = g ≫ π; rw [Category.assoc, hc])).trans (hk _ ?_).symm
    show (ν1 ≫ fB) ≫ b = g ≫ π
    rw [Category.assoc, hsqB.w, ← Category.assoc, hνb1, sq.w]
  have hsq : IsPullback g ν1 c fB := by
    refine IsPullback.of_bot ?_ hgc hsqB
    rw [hνb1, hc]
    exact sq
  have hcfin : IsFinite c := hFD _ _ _ _ ν1 g fB c hsq.flip hfBu inferInstance hfBq hfin1
  have : UniversallyOpen fB := UniversallyOpen.of_flat fB
  let U : B.Opens := ⟨fB.base '' (U1 : Set B1), fB.isOpenMap _ U1.isOpen⟩
  have hU1U : U1 ≤ fB ⁻¹ᵁ U := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨B, b, c, hb, hc, hcfin, hW, U, ?_, ?_, ?_⟩
  · exact fB.surjective.denseRange.dense_image fB.continuous hU1d
  · have hUY : ν1 ⁻¹ᵁ U1 = g ⁻¹ᵁ (c ⁻¹ᵁ U) ⊓ ν1 ⁻¹ᵁ U1 := by
      refine (inf_eq_right.2 fun w hw => ?_).symm
      show c (g w) ∈ fB.base '' (U1 : Set B1)
      refine ⟨ν1 w, hw, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hgc, Scheme.Hom.comp_apply]
    have hP := Scheme.Hom.isPullback_resLE hsq hU1U (le_refl (c ⁻¹ᵁ U)) hUY
    have h1 : ν1.resLE U1 (ν1 ⁻¹ᵁ U1) (by simp) = ν1 ∣_ U1 := Scheme.Hom.resLE_eq_morphismRestrict ν1
    have h2 : c.resLE U (c ⁻¹ᵁ U) le_rfl = c ∣_ U := Scheme.Hom.resLE_eq_morphismRestrict c
    rw [h1, h2] at hP
    have hQ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
        (fB.resLE U U1 hU1U) := by
      refine ⟨⟨⟨fun y => ?_⟩, IsZariskiLocalAtSource.resLE (P := @Flat) hU1U inferInstance⟩,
        IsZariskiLocalAtSource.resLE (P := @LocallyOfFinitePresentation) hU1U inferInstance⟩
      obtain ⟨x, hx, hxy⟩ := y.2
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      rw [Scheme.Hom.coe_resLE_apply]
      exact hxy
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) hP.flip hQ hU1i
  · refine (g.surjective.denseRange.dense_image g.continuous hU1d').mono ?_
    rintro _ ⟨w, hw, rfl⟩
    show c (g w) ∈ fB.base '' (U1 : Set B1)
    refine ⟨ν1 w, hw, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hgc, Scheme.Hom.comp_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescent
