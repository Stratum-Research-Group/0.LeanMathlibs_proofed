import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FlatPullbackBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_id_of_isLocallyPrincipal {X : Scheme.{u}} {J : X.IdealSheafData} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (𝟙 X) J := by
  refine ⟨by rwa [Scheme.IdealSheafData.comap_id], fun W g _ => ⟨g, Category.comp_id g, fun m hm => ?_⟩⟩
  rw [← hm, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.locally_principal_descends : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.LocallyPrincipalDescends.{u} := by
  intro X X' g I hfl hsu hqc hE
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X I
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I := hb
  have hbf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd b g) (I.comap g) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' B b I g hb
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso hbf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_id_of_isLocallyPrincipal hE)
  have hsi : IsIso (pullback.snd b g) := by
    have : pullback.snd b g = e.inv := by
      rw [← Category.id_comp (pullback.snd b g), ← e.inv_hom_id, Category.assoc, he, Category.comp_id]
    rw [this]; infer_instance
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) g := ⟨⟨hsu, hfl⟩, hqc⟩
  have hbi : IsIso b :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback b g).flip hQ hsi
  have h1 := _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_iso hb.1 (asIso b).symm
  rwa [Iso.symm_hom, asIso_inv, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.blowup_descends_of_locally_principal_descends (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.LocallyPrincipalDescends.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescends.{u} := by
  intro X X' Z Z' _ π π' g h I sq hfl hsu hqc hb'
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X I
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I := hb
  have hgfl : Flat g := MorphismProperty.of_isPullback (P := @Flat) sq.flip hfl
  have hgsu : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsu
  have hgqc : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip hqc
  have hEZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π) := by
    refine hEC _ _ g _ hgfl hgsu hgqc ?_
    rw [← Scheme.IdealSheafData.comap_comp, sq.w, Scheme.IdealSheafData.comap_comp]
    exact hb'.1
  obtain ⟨c, hc, -⟩ := hb.2 Z π hEZ
  have hbf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd b h) (I.comap h) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' B b I h hb
  have hw : (g ≫ c) ≫ b = π' ≫ h := by rw [Category.assoc, hc, sq.w]
  let c' : Z' ⟶ pullback b h := pullback.lift (g ≫ c) π' hw
  have hc' : c' ≫ pullback.snd b h = π' := pullback.lift_snd _ _ _
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso hbf hb'
  have hce : c' = e.hom := by
    obtain ⟨k, -, hk⟩ := hbf.2 Z' π' hb'.1
    exact (hk c' hc').trans (hk e.hom he).symm
  have hc'i : IsIso c' := by rw [hce]; infer_instance
  have hsq : IsPullback g c' c (pullback.fst b h) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback b h)
    rw [hc', hc]
    exact sq
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (pullback.fst b h) := by
    have t := (IsPullback.of_hasPullback b h).flip
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) t hsu,
      MorphismProperty.of_isPullback (P := @Flat) t hfl⟩, MorphismProperty.of_isPullback (P := @QuasiCompact) t hqc⟩
  have hci : IsIso c :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip hQ hc'i
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_iso_comp hb (asIso c)
  rwa [asIso_hom, hc] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.blowup_descends : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescends.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.blowup_descends_of_locally_principal_descends _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.locally_principal_descends

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescent
