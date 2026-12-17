import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

section

variable {A : Type u} [CommRing A]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection (r : A) : Γ(Spec (CommRingCat.of A), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv r

noncomputable scoped instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.stalkAlgebra (x : PrimeSpectrum A) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra A x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.germ_globalSection (x : PrimeSpectrum A) (r : A) :
    (Spec (CommRingCat.of A)).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection r) =
      algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk x) r := rfl

scoped instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isLocalization_stalk (x : PrimeSpectrum A) :
    IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk A x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isUnit_germ_globalSection_iff (x : PrimeSpectrum A) (r : A) :
    IsUnit ((Spec (CommRingCat.of A)).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection r)) ↔ r ∉ x.asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.germ_globalSection]
  exact IsLocalization.AtPrime.isUnit_to_map_iff ((Spec (CommRingCat.of A)).presheaf.stalk x) x.asIdeal r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_zeroLocus_globalSection_iff (x : PrimeSpectrum A) (r : A) :
    (show Spec (CommRingCat.of A) from x) ∈ (Spec (CommRingCat.of A)).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection r} ↔ r ∈ x.asIdeal := by
  rw [Scheme.mem_zeroLocus_iff]
  constructor
  · intro h
    have := h _ rfl
    rw [Scheme.mem_basicOpen _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection r) x trivial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isUnit_germ_globalSection_iff] at this
    exact not_not.1 this
  · intro h f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [Scheme.mem_basicOpen _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection r) x trivial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isUnit_germ_globalSection_iff]
    exact not_not.2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.not_isUnit_stalkSpecializes_iff {y y' : PrimeSpectrum A} (h : y' ⤳ y)
    (g : (Spec (CommRingCat.of A)).presheaf.stalk y) :
    ¬ IsUnit ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h g) ↔
      g ∈ y'.asIdeal.map (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y)) := by
  have hle : y'.asIdeal ≤ y.asIdeal := (PrimeSpectrum.le_iff_specializes y' y).2 h
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl g
  have hψ : ∀ r : A, (Spec (CommRingCat.of A)).presheaf.stalkSpecializes h
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y) r) =
      algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y') r := fun r => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.germ_globalSection, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.germ_globalSection]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ h _
  have hspec := IsLocalization.mk'_spec ((Spec (CommRingCat.of A)).presheaf.stalk y) a s
  have h2 := congrArg ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h).hom hspec
  rw [map_mul] at h2
  change _ * ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h)
    (algebraMap A _ s) = ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h) (algebraMap A _ a) at h2
  rw [hψ, hψ] at h2
  have hs : IsUnit (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y') (s : A)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ y'.asIdeal _).2 (fun hs' => s.2 (hle hs'))
  have hu : IsUnit ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h
      (IsLocalization.mk' ((Spec (CommRingCat.of A)).presheaf.stalk y) a s)) ↔ a ∉ y'.asIdeal := by
    rw [show (a ∉ y'.asIdeal) ↔ IsUnit (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y') a) from
      (IsLocalization.AtPrime.isUnit_to_map_iff _ y'.asIdeal a).symm, ← h2, IsUnit.mul_iff]
    exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
  rw [hu, not_not, IsLocalization.mk'_mem_map_algebraMap_iff y.asIdeal.primeCompl]
  constructor
  · intro ha; exact ⟨1, y.asIdeal.primeCompl.one_mem, by rwa [one_mul]⟩
  · rintro ⟨t, ht, hta⟩
    exact ((y'.2.mem_or_mem hta).resolve_left fun ht' => ht (hle ht'))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_map_algebraMap_stalk {y y' : PrimeSpectrum A} (hle : y'.asIdeal ≤ y.asIdeal) :
    (y'.asIdeal.map (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y))).comap
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.stalk y)) = y'.asIdeal :=
  IsLocalization.under_map_of_isPrime_disjoint y.asIdeal.primeCompl _ y'.2
    (Set.disjoint_left.2 fun a ha ha' => ha (hle ha'))

end

end

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isIrreducibleComponentOf_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) {Z : Set X}
    {B : Set Y} (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (h ⁻¹' B)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf (h '' Z) B := by
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨?_, h2.image h h.continuous.continuousOn, fun Z' hZ' hsub hB => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact h1 hz
  · have hirr : IsIrreducible (h ⁻¹' Z') := by
      rw [← h.image_symm]; exact hZ'.image h.symm h.symm.continuous.continuousOn
    have e : h ⁻¹' Z' = Z := h3 _ hirr (Set.image_subset_iff.1 hsub) (Set.preimage_mono hB)
    rw [← e, h.image_preimage]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.sncInput_preimage_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) {ι : Type} (B : ι → Set Y)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B (⊤ : Y.IdealSheafData)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (fun n => e.hom.base ⁻¹' B n) (⊤ : X.IdealSheafData) := by
  obtain ⟨⟨hcl, hfin, hcomp, -⟩, hgood, -⟩ := h
  have hopen : IsOpenMap e.hom.base := e.hom.isOpenEmbedding.isOpenMap
  refine ⟨⟨fun n => ⟨(hcl n).1.preimage e.hom.continuous,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap e.hom.continuous hopen (hcl n).1 (hcl n).2⟩,
    hfin.subset fun n ⟨x, hx⟩ => ⟨_, hx⟩, fun a b hab Z hZ hZ' => ?_, ?_⟩, fun x => ?_, ?_⟩
  · exact hcomp a b hab _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isIrreducibleComponentOf_image (Scheme.homeoOfIso e) hZ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isIrreducibleComponentOf_image (Scheme.homeoOfIso e) hZ')
  · rw [Scheme.IdealSheafData.support_top]
    simp
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap e.hom B ⊤ x (hgood (e.hom x))
    rwa [Scheme.IdealSheafData.comap_top] at this
  · rw [Scheme.IdealSheafData.support_top]
    simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
