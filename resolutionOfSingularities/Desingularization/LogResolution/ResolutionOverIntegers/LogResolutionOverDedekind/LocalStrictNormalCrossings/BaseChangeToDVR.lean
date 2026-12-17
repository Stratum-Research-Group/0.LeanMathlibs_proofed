import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.Preliminaries.FlatDescent.RegularLocalFibers.FlatRegularFibers
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ReducedOfFlatDomainFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace RegularBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem comap_eq_iff_eq_maximalIdeal {R O : Type u} [CommRing R] [CommRing O] [IsLocalRing O] (φ : R →+* O) (M : Ideal R) [M.IsMaximal]
    (hmap : Ideal.map φ M = IsLocalRing.maximalIdeal O) (P : Ideal O) [P.IsPrime] :
    P.comap φ = M ↔ P = IsLocalRing.maximalIdeal O := by
  constructor
  · intro hP
    refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) ?_
    rw [← hmap, Ideal.map_le_iff_le_comap, hP]
  · rintro rfl
    have hle : M ≤ (IsLocalRing.maximalIdeal O).comap φ := by rw [← Ideal.map_le_iff_le_comap, hmap]
    exact ((‹M.IsMaximal›.eq_of_le (Ideal.IsPrime.comap φ (hK := inferInstance)).ne_top hle)).symm

theorem mem_fiberOver_iff_eq_closedPoint {R O : Type u} [CommRing R] [CommRing O] [IsLocalRing O] (φ : R →+* O) (M : Ideal R) [M.IsMaximal]
    (hmap : Ideal.map φ M = IsLocalRing.maximalIdeal O) {Y Y' : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (g : Y' ⟶ Y)
    (h : Y' ⟶ Spec (CommRingCat.of O)) (hw : g ≫ f = h ≫ Spec.map (CommRingCat.ofHom φ)) (y' : Y') :
    g.base y' ∈ fiberOver f M ↔ h.base y' = IsLocalRing.closedPoint O := by
  have e : f.base (g.base y') = (Spec.map (CommRingCat.ofHom φ)).base (h.base y') := by
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
  change PrimeSpectrum.asIdeal (f.base (g.base y')) = M ↔ _
  rw [e]
  have key : ∀ p : PrimeSpectrum O, p.asIdeal.comap φ = M ↔ p = IsLocalRing.closedPoint O := fun p => by
    rw [comap_eq_iff_eq_maximalIdeal φ M hmap p.asIdeal]
    exact ⟨fun h1 => PrimeSpectrum.ext h1, fun h1 => by rw [h1]; rfl⟩
  exact key (h.base y')

theorem flat_of_isPullback {R O : Type u} [CommRing R] [CommRing O] (φ : R →+* O) (hfl : (letI := φ.toAlgebra; Module.Flat R O))
    {Y Y' : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)} {g : Y' ⟶ Y} {h : Y' ⟶ Spec (CommRingCat.of O)}
    (hP : IsPullback g h f (Spec.map (CommRingCat.ofHom φ))) : Flat g := by
  have hFl : Flat (Spec.map (CommRingCat.ofHom φ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI := φ.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr hfl
  exact MorphismProperty.of_isPullback (P := @Flat) hP.flip hFl

theorem hasRegularLocalFibers_stalkMap {R O : Type u} [CommRing R] [CommRing O] [IsNoetherianRing R] [IsNoetherianRing O] (φ : R →+* O)
    (hfl : (letI := φ.toAlgebra; Module.Flat R O)) (hg : (letI := φ.toAlgebra; CohenStructureAndGRings.HasNoetherianGeometricallyRegularFibers R O))
    {Y Y' : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)} {g : Y' ⟶ Y} {h : Y' ⟶ Spec (CommRingCat.of O)}
    (hP : IsPullback g h f (Spec.map (CommRingCat.ofHom φ))) [LocallyOfFiniteType f] (y' : Y') :
    CohenStructureAndGRings.HasRegularLocalFibers (g.stalkMap y').hom := by
  letI := φ.toAlgebra
  exact Desingularization.LogResolution.SeparableExtensions.FlatRegularFibers.hasRegularLocalFibers_stalkMap_of_isPullback (A := R) (B := O) ⟨hfl, hg⟩ hP y'

theorem isReduced_of_isPullback {R O : Type u} [CommRing R] [CommRing O] [IsNoetherianRing R] [IsNoetherianRing O] (φ : R →+* O)
    (hfl : (letI := φ.toAlgebra; Module.Flat R O)) (hg : (letI := φ.toAlgebra; CohenStructureAndGRings.HasNoetherianGeometricallyRegularFibers R O))
    {Y Y' : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)} {g : Y' ⟶ Y} {h : Y' ⟶ Spec (CommRingCat.of O)}
    (hP : IsPullback g h f (Spec.map (CommRingCat.ofHom φ))) [LocallyOfFiniteType f] [IsReduced Y] : IsReduced Y' := by
  have := flat_of_isPullback φ hfl hP
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : ∀ y' : Y', _root_.IsReduced (Y'.presheaf.stalk y') := fun y' =>
    CohenStructureAndGRings.LocalResolutionPropertyOfCompletion.isReduced_of_flat_of_isDomain_fiber (g.stalkMap y').hom (Flat.stalkMap g y') (fun Q _ _ => by
      have := hasRegularLocalFibers_stalkMap φ hfl hg hP y' Q
      exact (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing _).1)
  exact isReduced_of_isReduced_stalk Y'

theorem bijOn_closedFiber_and_isClosed_image {R O : Type u} [CommRing R] [CommRing O] [IsLocalRing O] (φ : R →+* O) (M : Ideal R) [M.IsMaximal]
    (hmap : Ideal.map φ M = IsLocalRing.maximalIdeal O)
    (hs : Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)).comp φ))
    {Y Y' : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)} {g : Y' ⟶ Y} {h : Y' ⟶ Spec (CommRingCat.of O)}
    (hP : IsPullback g h f (Spec.map (CommRingCat.ofHom φ))) :
    Set.BijOn g.base (h.base ⁻¹' {IsLocalRing.closedPoint O}) (fiberOver f M) ∧
    (∀ T : Set Y', T ⊆ h.base ⁻¹' {IsLocalRing.closedPoint O} → IsClosed T → IsClosed (g.base '' T)) := by
  let Sm : Spec (CommRingCat.of (IsLocalRing.ResidueField O)) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))
  have hsq := IsPullback.of_hasPullback h Sm
  have hout := hsq.paste_horiz hP
  have hClosedImmersion : IsClosedImmersion (Sm ≫ Spec.map (CommRingCat.ofHom φ)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact IsClosedImmersion.spec_of_surjective _ hs
  have : IsClosedImmersion (pullback.fst h Sm ≫ g) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hout.flip hClosedImmersion
  have hemb := (pullback.fst h Sm ≫ g).isClosedEmbedding
  have hcp : Sm.base (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint O :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue O)
  have hrange : ∀ y' : Y', h.base y' = IsLocalRing.closedPoint O → ∃ z, (pullback.fst h Sm).base z = y' := by
    intro y' hy
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hsq y' (IsLocalRing.closedPoint _) (by rw [hy, hcp])
    exact ⟨z, hz⟩
  refine ⟨⟨fun y' hy => (mem_fiberOver_iff_eq_closedPoint φ M hmap f g h hP.w y').2 hy, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain ⟨za, rfl⟩ := hrange a ha
    obtain ⟨zb, rfl⟩ := hrange b hb
    refine congrArg _ (hemb.injective ?_)
    change (pullback.fst h Sm ≫ g).base za = (pullback.fst h Sm ≫ g).base zb
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hab
  · intro y hy
    have e : f.base y = (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O) :=
      PrimeSpectrum.ext (hy.trans ((comap_eq_iff_eq_maximalIdeal φ M hmap _).2 rfl).symm)
    obtain ⟨y', h1, h2⟩ := Scheme.exists_preimage_of_isPullback hP y _ e
    exact ⟨y', h2, h1⟩
  · intro T hT hTc
    have hE : g.base '' T = (pullback.fst h Sm ≫ g).base '' ((pullback.fst h Sm).base ⁻¹' T) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨z, rfl⟩ := hrange a (hT ha)
        exact ⟨z, ha, by rw [Scheme.Hom.comp_apply]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, by rw [Scheme.Hom.comp_apply]⟩
    rw [hE]
    exact hemb.isClosedMap _ (hTc.preimage (pullback.fst h Sm).base.hom.continuous)

end RegularBaseChange

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
