import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.InvertibleOnStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.LocalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LogResolutionOverPowerSeries
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.NonStrictNormalCrossingsLocus

namespace BlowupRemovingMaximalPoint

set_option maxHeartbeats 1600000 in
theorem exists_blowup_removing_maximal_point_invertible_off (hL : StrictNormalCrossingsReduction.LocalStrictNormalCrossingsResolutionOfLocalLogResolution.{u}) (hI : StrictNormalCrossingsReduction.StrictNormalCrossingsAtIffOfIsIsoStalkMap.{u})
    (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] (B : Closeds X) (hsing : CohenStructureAndGRings.nonRegularLocus X ⊆ B)
    (hint : interior (B : Set X) = ∅)
    (J : X.IdealSheafData) (X' : Scheme.{u}) (π : X' ⟶ X) (hJ : (J.support : Set X) ⊆ B) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J)
    (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.vanishingIdeal B).comap π))
    (Phi Z : Set X) (hZc : IsClosed Z) (hZB : Z ⊆ B) (hZPhi : Z ⊆ Phi) (hZ : π.base '' nonStrictNormalCrossingsLocus π B ⊆ Z)
    (hInv : ∀ y : X, y ∉ Phi → ElkikReduction.IsInvertibleAt J y)
    (x : X) (hxZ : x ∈ Z) (hmax : ∀ y ∈ Z, y ⤳ x → y = x)
    (hLoc : LocalLogResolution.{u} (X.presheaf.stalk x)) :
    ∃ (K : X.IdealSheafData) (X'' : Scheme.{u}) (π'' : X'' ⟶ X),
      (K.support : Set X) ⊆ B ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π'' K ∧
        Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.vanishingIdeal B).comap π'') ∧
        π''.base '' nonStrictNormalCrossingsLocus π'' B ⊆ Z ∧ x ∉ π''.base '' nonStrictNormalCrossingsLocus π'' B ∧ ∀ y : X, y ∉ Phi → ElkikReduction.IsInvertibleAt K y := by
  classical
  have hxB : x ∈ (B : Set X) := hZB hxZ
  set g := X.fromSpecStalk x with hg
  haveI : QuasiCompact g := quasiCompact_fromSpecStalk X x
  haveI : Flat g := by
    obtain ⟨U, hU', hxU'⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
      first
        | (obtain ⟨W, hW, hxW, -⟩ :=
            exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
           exact ⟨W, hW, hxW⟩)
        | (obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
            (X.isBasis_affineOpens).exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
           exact ⟨W, hW, hxW⟩)
        | (obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
            (isBasis_affineOpens X).exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
           exact ⟨W, hW, hxW⟩)
        | (obtain ⟨y, hy⟩ := X.affineCover.covers x
           exact ⟨(X.affineCover.map _).opensRange, isAffineOpen_opensRange _, ⟨y, hy⟩⟩)
        | (obtain ⟨y, hy⟩ := X.affineCover.exists_eq x
           exact ⟨(X.affineCover.f _).opensRange, isAffineOpen_opensRange _, ⟨y, hy⟩⟩)
    have hflat : (X.presheaf.germ U x hxU').hom.Flat := by
      letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU').hom.toAlgebra
      haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk x)
          (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal :=
        hU'.isLocalization_stalk ⟨x, hxU'⟩
      have hfl : Module.Flat Γ(X, U) (X.presheaf.stalk x) := by
        first
          | exact IsLocalization.flat _ (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal.primeCompl
          | exact IsLocalization.flat (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal.primeCompl
          | exact IsLocalization.flat _ _
          | exact IsLocalization.flat _
          | exact IsLocalization.flat
          | infer_instance
      first
        | exact hfl
        | exact RingHom.flat_algebraMap_iff.mpr hfl
    have hSpec : Flat (Spec.map (X.presheaf.germ U x hxU')) := by
      first
        | exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat
        | exact HasRingHomProperty.Spec_iff.mpr hflat
    have heq : g = Spec.map (X.presheaf.germ U x hxU') ≫ hU'.fromSpec := by
      rw [hg, ← hU'.fromSpecStalk_eq_fromSpecStalk hxU']
      first
        | rfl
        | simp only [IsAffineOpen.fromSpecStalk]
        | simp [IsAffineOpen.fromSpecStalk]
    rw [heq]
    infer_instance
  haveI : LocallyOfFiniteType π := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπ
  haveI : IsNoetherian X' := CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hπ
  set h := pullback.fst π g with hh
  set b := pullback.snd π g with hb'
  have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b (J.comap g) := isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hπ g
  haveI : IsReduced (pullback π g) := isReduced_of_isBlowupAlongIdealSheaf hb
  haveI : IsPreimmersion h := inferInstance
  haveI : Flat h := by
    first
      | infer_instance
      | exact MorphismProperty.pullback_fst (P := @Flat) _ _ ‹Flat g›
  haveI : LocallyOfFiniteType b := inferInstance
  haveI : IsLocallyNoetherian (pullback π g) := LocallyOfFiniteType.isLocallyNoetherian b
  have hcond : ∀ p, π (h p) = g (b p) := by
    intro p
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  set BS : Closeds (pullback π g : Scheme.{u}) := preimageCloseds h (preimageCloseds π B) with hBS
  have hsnc_h : ∀ p, AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal BS) p ↔
      AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π B)) (h p) := fun p =>
    hI (pullback π g) X' h (preimageCloseds π B) p (isIso_stalkMap_of_flat_of_isPreimmersion h p)
  have hsingX' := nonRegularLocus_subset_preimageCloseds hπ B hJ hsing
  have hsingS : CohenStructureAndGRings.nonRegularLocus (pullback π g) ⊆ (BS : Set (pullback π g : Scheme.{u})) := by
    intro p hp
    haveI := isIso_stalkMap_of_flat_of_isPreimmersion h p
    exact hsingX' ((mem_nonRegularLocus_iff_of_isIso h p).mp hp)
  have hintS : interior (BS : Set (pullback π g : Scheme.{u})) = ∅ :=
    MaximalIrreducibleSubsets.interior_preimage_eq_empty h (Flat.generalizingMap h) _ (preimageCloseds π B).isClosed
      (interior_preimageCloseds_eq_empty_of_isBlowupAlongIdealSheaf hπ B hint)
  have hbx : ∀ p, b p = IsLocalRing.closedPoint _ → π (h p) = x := by
    intro p hp
    rw [hcond, hp, hg, Scheme.fromSpecStalk_closedPoint]
  have hfibS : b.base ⁻¹' {IsLocalRing.closedPoint _} ⊆ (BS : Set (pullback π g : Scheme.{u})) := by
    intro p hp
    show π (h p) ∈ (B : Set X)
    rw [hbx p hp]; exact hxB
  have hES : ∃ E : (pullback π g).IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E ∧
      (E.support : Set (pullback π g : Scheme.{u})) = BS := by
    refine ⟨((Scheme.IdealSheafData.vanishingIdeal B).comap π).comap h,
      isLocallyGeneratedByNonZeroDivisor_comap_of_flat hE h, ?_⟩
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    ext p
    simp [hBS, preimageCloseds]
  have hoff : ∀ p : (pullback π g : Scheme.{u}), p ∉ b.base ⁻¹' {IsLocalRing.closedPoint _} →
      AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal BS) p := by
    intro p hp
    by_contra hc
    rw [hsnc_h] at hc
    have h2 : π (h p) ∈ Z := hZ ⟨_, hc, rfl⟩
    have h4 : π (h p) ⤳ x := by
      rw [hcond]
      have : g (b p) ∈ Set.range (X.fromSpecStalk x) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    have h5 := hmax _ h2 h4
    apply hp
    apply g.isEmbedding.injective
    show g (b p) = g (IsLocalRing.closedPoint _)
    rw [← hcond, h5, hg, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨JS, S'', πS, hJS, hπS, hsncS⟩ :=
    hL (X.presheaf.stalk x) hLoc (pullback π g) b (J.comap g) hb inferInstance BS hsingS hintS hfibS hES hoff
  haveI : Mono h := inferInstance
  haveI : QuasiCompact h := inferInstance
  set J' := JS.map h with hJ'
  obtain ⟨X'', π', hπ'⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X' J'
  haveI : IsNoetherian X'' := CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hπ'
  haveI : LocallyOfFiniteType π' := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπ'
  have hJ'Z : (J'.support : Set X') ⊆ π.base ⁻¹' Z := by
    rw [hJ', Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    refine closure_minimal ?_ (hZc.preimage π.base.hom.continuous)
    rintro _ ⟨p, hp, rfl⟩
    show π (h p) ∈ Z
    rw [hbx p (hJS hp)]; exact hxZ
  obtain ⟨K, hK, hKsupp⟩ := CohenStructureAndGRings.blowupCompIsBlowup X X' X'' π π' J J' hπ hπ'
  refine ⟨K, X'', π' ≫ π, ?_, hK, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases hKsupp ht with h1 | ⟨y, hy, rfl⟩
    · exact hJ h1
    · exact hZB (hJ'Z hy)
  · rw [Scheme.IdealSheafData.comap_comp]
    exact CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hπ' hE
  · rintro _ ⟨w, hw, rfl⟩
    show π (π' w) ∈ Z
    by_cases hc : π' w ∈ J'.support
    · exact hJ'Z hc
    · exact hZ ⟨_, mem_nonStrictNormalCrossingsLocus_of_not_mem_support hI hπ' π B w hw hc, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    have hbP : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π' h) JS := isBlowupAlongIdealSheaf_pullback_snd_of_map h JS hπ'
    obtain ⟨e, he⟩ := hbP.exists_iso hπS
    have hw' : w ∈ Set.range (pullback.fst π' h) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hh, Scheme.Pullback.range_fst,
        Set.mem_preimage, hg, Scheme.range_fromSpecStalk]
      show π (π' w) ⤳ x
      rw [← Scheme.Hom.comp_apply, hwx]
    obtain ⟨q, rfl⟩ := hw'
    haveI : IsPreimmersion (pullback.fst π' h) := inferInstance
    haveI : Flat (pullback.fst π' h) := inferInstance
    haveI : LocallyOfFiniteType πS := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπS
    haveI : IsLocallyNoetherian S'' := LocallyOfFiniteType.isLocallyNoetherian πS
    haveI : LocallyOfFiniteType (pullback.snd π' h) := inferInstance
    haveI : IsLocallyNoetherian (pullback π' h) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π' h)
    have h2 : AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds e.hom (preimageCloseds πS BS))) q :=
      (hI _ _ e.hom _ q inferInstance).mpr (hsncS (e.hom q))
    have h3 : preimageCloseds e.hom (preimageCloseds πS BS) = preimageCloseds (pullback.fst π' h) (preimageCloseds (π' ≫ π) B) := by
      rw [hBS, ← preimageCloseds_comp, ← preimageCloseds_comp, ← preimageCloseds_comp, ← preimageCloseds_comp]
      rw [he, ← pullback.condition, Category.assoc]
    rw [h3] at h2
    exact hw ((hI _ _ (pullback.fst π' h) _ q
      (isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst π' h) q)).mp h2)
  · intro y hy
    refine ElkikReduction.isInvertibleAt_blowup_comp X X' X'' π π' J K J' hπ hπ' hK y (hInv y hy)
      (fun w hw => ElkikReduction.SupportComplement.isInvertibleAt_of_not_mem_support J' w (fun hc => hy (hZPhi ?_)))
    rw [← hw]
    exact hJ'Z hc

end BlowupRemovingMaximalPoint

theorem existsBlowupRemovingPointInvertibleOff : ExistsBlowupRemovingPointInvertibleOff.{u} :=
  fun X _ _ B hsing hint J X' π hJ hπ hE Phi Z hZc hZB hZPhi hZ hInv x hxZ hmax hLoc =>
    BlowupRemovingMaximalPoint.exists_blowup_removing_maximal_point_invertible_off StrictNormalCrossingsReduction.localStrictNormalCrossingsResolutionOfLocalLogResolution StrictNormalCrossingsReduction.strictNormalCrossingsAtIffOfIsIsoStalkMap X B hsing hint J X' π hJ hπ hE Phi Z hZc hZB hZPhi hZ hInv x
      hxZ hmax hLoc

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings
