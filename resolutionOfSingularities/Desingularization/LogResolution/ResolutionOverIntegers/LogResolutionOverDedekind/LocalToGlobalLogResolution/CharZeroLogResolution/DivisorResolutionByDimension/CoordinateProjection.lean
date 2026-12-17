import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.StalkwisePrincipalIdealDomain
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.NormalCrossingsPositionOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.AffineSpaceProduct
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.CoordinateSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.AffineSpaceLinearEmbeddings
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrongResolution.PrincipalizationWithRadicalCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

namespace StalkwisePrincipalCenter

theorem isPrincipalIdealRing_of_isLocalization {R S : Type u} [CommRing R] [IsPrincipalIdealRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] : IsPrincipalIdealRing S :=
  ⟨fun J => by
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ideal.under R J)).principal
    refine ⟨algebraMap R S a, ?_⟩
    rw [← IsLocalization.map_under M S J, ha]
    exact (Ideal.map_span _ _).trans (by rw [Set.image_singleton])⟩

theorem isStalkwisePrincipalIdealDomain_spec (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] : IsStalkwisePrincipalIdealDomain (Spec (CommRingCat.of R)) := by
  intro y0
  let y : PrimeSpectrum R := y0
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have h3 : IsDomain ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ y.asIdeal.primeCompl_le_nonZeroDivisors
  have h4 : IsPrincipalIdealRing ((Spec.structureSheaf R).presheaf.stalk y) := isPrincipalIdealRing_of_isLocalization y.asIdeal.primeCompl
  exact ⟨h3, h4⟩

theorem isStalkwisePrincipalIdealDomain_affineSpaceFin_one (k : Type u) [Field k] : IsStalkwisePrincipalIdealDomain (affineSpaceFin k 1) := by
  have h1 : IsPrincipalIdealRing (MvPolynomial (ULift.{u} (Fin 1)) k) :=
    IsPrincipalIdealRing.of_surjective (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).symm.toRingEquiv.toRingHom
      (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).symm.surjective
  exact isStalkwisePrincipalIdealDomain_of_isIso (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).hom (isStalkwisePrincipalIdealDomain_spec _)

theorem coord_ne_zero (k : Type u) [Field k] (m : ℕ) (t : Fin m) :
    AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u} t) ≠ 0 := by
  intro h0
  have h1 := AffineSpace.SpecIso_inv_appTop_coord (n := ULift.{u} (Fin m)) (CommRingCat.of k) (ULift.up t)
  rw [h0, map_zero] at h1
  have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom.hom h1
  rw [map_zero] at h2
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom (MvPolynomial.X (ULift.up t))) =
      MvPolynomial.X (ULift.up t) := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]; rfl
  exact MvPolynomial.X_ne_zero (R := k) (ULift.up.{u} t) (h3.symm.trans h2.symm)

theorem stalkIdeal_ofIdealTop {X : Scheme.{u}} (J : Ideal Γ(X, ⊤)) (x : X) :
    stalkIdeal (Scheme.IdealSheafData.ofIdealTop J) x = J.map (X.presheaf.germ ⊤ x trivial).hom := by
  obtain ⟨U, hx⟩ := StalkIdealGerm.exists_affineOpen_mem X x
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hx, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp,
    TopCat.Presheaf.germ_res]

theorem stalkIdeal_coordSubspaceIdeal_ne_bot (k : Type u) [Field k] (y : affineSpaceFin k 1) :
    stalkIdeal (coordSubspaceIdeal k 1 {0}) y ≠ ⊥ := by
  rw [coordSubspaceIdeal_singleton, stalkIdeal_ofIdealTop, Ideal.map_span, Set.image_singleton, Ne,
    Ideal.span_singleton_eq_bot]
  intro h0
  exact coord_ne_zero k 1 0 (germ_injective_of_isIntegral _ (U := ⊤) y trivial (h0.trans (map_zero _).symm))

theorem nonzeroOnComponents_coordSubspaceIdeal (k : Type u) [Field k] : NonzeroOnComponents (coordSubspaceIdeal k 1 {0}) := by
  refine nonzeroOnComponents_of_support_ne_univ _ fun h => ?_
  have h1 : genericPoint (affineSpaceFin k 1) ∈ ((coordSubspaceIdeal k 1 {0}).support : Set ↥(affineSpaceFin k 1)) := by
    rw [h]; trivial
  have h2 := (memSupportIffStalkIdealNeTop _ _ _).1 h1
  have h3 := stalkIdeal_coordSubspaceIdeal_ne_bot k (genericPoint (affineSpaceFin k 1))
  let _ : Field ((affineSpaceFin k 1).presheaf.stalk (genericPoint (affineSpaceFin k 1))) :=
    inferInstanceAs (Field (affineSpaceFin k 1).functionField)
  exact (Ideal.eq_bot_or_top _).elim h3 h2

theorem smooth_affineSpace (k : Type u) [Field k] (n : Type u) [Finite n] :
    Smooth (AffineSpace n (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) := by
  have hs : Algebra.Smooth k (MvPolynomial n k) := ⟨inferInstance, inferInstance⟩
  have hC : Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial n k))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs)
  have he : AffineSpace n (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) =
      (AffineSpace.SpecIso n (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial n k)) := by
    have h0 : (AffineSpace.SpecIso n (CommRingCat.of k)).inv ≫
        AffineSpace n (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial n k)) := AffineSpace.SpecIso_inv_over _
    rw [← h0, Iso.hom_inv_id_assoc]
  rw [he]
  infer_instance

noncomputable def coordinateProjection (k : Type u) [Field k] (m : ℕ) (t : Fin m) : affineSpaceFin k m ⟶ affineSpaceFin k 1 :=
  AffineSpace.reindex (fun _ : ULift.{u} (Fin 1) => ULift.up.{u} t) (Spec (CommRingCat.of k))

theorem coordinateProjection_comp_affineSpaceFinToSpec (k : Type u) [Field k] (m : ℕ) (t : Fin m) :
    coordinateProjection k m t ≫ affineSpaceFinToSpec k 1 = affineSpaceFinToSpec k m :=
  AffineSpace.reindex_over _ _

theorem smooth_coordinateProjection (k : Type u) [Field k] (m : ℕ) (t : Fin m) : Smooth (coordinateProjection k m t) := by
  classical
  let e : ULift.{u} (Fin 1) ⊕ {j : ULift.{u} (Fin m) // ¬ j = ULift.up t} ≃ ULift.{u} (Fin m) :=
    (Equiv.sumCongr (Equiv.ofUnique (ULift.{u} (Fin 1)) {j : ULift.{u} (Fin m) // j = ULift.up t}) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j : ULift.{u} (Fin m) => j = ULift.up t))
  have he : (fun a : ULift.{u} (Fin 1) => e (Sum.inl a)) = fun _ => ULift.up t := by
    funext a
    exact (Equiv.ofUnique (ULift.{u} (Fin 1)) {j : ULift.{u} (Fin m) // j = ULift.up t} a).2
  have hpb := isPullback_reindex_of_sumEquiv e (Spec (CommRingCat.of k))
  rw [he] at hpb
  exact MorphismProperty.of_isPullback (P := @Smooth) hpb.flip (smooth_affineSpace k _)

theorem coordSubspaceIdeal_comap_coordinateProjection (k : Type u) [Field k] (m : ℕ) (t : Fin m) :
    (coordSubspaceIdeal k 1 {0}).comap (coordinateProjection k m t) = coordSubspaceIdeal k m {t} := by
  rw [coordSubspaceIdeal_singleton, coordSubspaceIdeal_singleton, Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span,
    Set.image_singleton]
  congr 3
  exact AffineSpace.reindex_appTop_coord _ _ _

theorem isNoetherian_of_locallyOfFiniteType_of_quasiCompact {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact {}

theorem inStrictNormalCrossingPosition_nil {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] :
    InStrictNormalCrossingPosition p ([] : List X.IdealSheafData) := by
  refine ⟨by simp, fun x => ?_⟩
  obtain ⟨U, m, hxU, -, ⟨c⟩⟩ := exists_etaleChart p x
  exact ⟨U, hxU, m, c, fun _ => none, by simp, by simp, by simp⟩

theorem isLocallyGeneratedByNonZeroDivisor_center_comap_line (k : Type u) [Field k] [CharZero k] (U : Scheme.{u}) (q : U ⟶ Spec (CommRingCat.of k)) [Smooth q]
    [LocallyOfFiniteType q] [QuasiCompact q] (f : U ⟶ affineSpaceFin k 1) [Smooth f] (hf : f ≫ affineSpaceFinToSpec k 1 = q)
    (J : U.IdealSheafData) (hJ : J = (coordSubspaceIdeal k 1 {0}).comap f) (hI : NonzeroOnComponents J)
    (hE : InStrictNormalCrossingPosition q ([] : List U.IdealSheafData)) :
    ∀ j, j < (principalizationWithRadicalCenters k U q J hI [] hE).toSequenceOfBlowups.length →
      Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((principalizationWithRadicalCenters k U q J hI [] hE).toSequenceOfBlowups.center j) := by
  subst hJ
  have : Smooth (affineSpaceFinToSpec k 1) := smooth_affineSpace k _
  have hN : IsNoetherian (affineSpaceFin k 1) := isNoetherian_of_locallyOfFiniteType_of_quasiCompact (affineSpaceFinToSpec k 1)
  have hpb := isFunctorialPrincipalization_principalizationWithRadicalCenters.smooth_pullback k (affineSpaceFin k 1) (affineSpaceFinToSpec k 1)
    (coordSubspaceIdeal k 1 {0}) (nonzeroOnComponents_coordSubspaceIdeal k) [] (inStrictNormalCrossingPosition_nil _) U q f hf hI hE
  exact center_isLocallyGeneratedByNonZeroDivisor_of_flat f hpb fun i hi => center_isLocallyGeneratedByNonZeroDivisor_of_isStalkwisePID _ (isStalkwisePrincipalIdealDomain_affineSpaceFin_one k) (stalkIdeal_coordSubspaceIdeal_ne_bot k) i hi

theorem isSimpleNormalCrossingsBoundaryAt_singleton_list {X : Scheme.{u}} (P : X.IdealSheafData) (x : X) (h : IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x) :
    IsSimpleNormalCrossingsBoundaryAt (fun j : Fin [P].length => [P].get j) [] x := by
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (fun _ => some (Sum.inl ())) ?_ ?_ ?_ h
  · intro j j' _ _ _
    rcases j with j | j
    · rcases j' with j' | j'
      · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) j j')
      · exact j'.elim0
    · exact j.elim0
  · intro j hj
    exact absurd hj (by simp)
  · intro j i hj
    obtain rfl := Option.some.inj hj
    rcases j with j | j
    · have hj1 : [P].get j = P := by
        have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst this; rfl
      show stalkIdeal ([P].get j) x = stalkIdeal P x
      rw [hj1]
    · exact j.elim0

theorem isInvertibleAt_center_principalizationWithRadicalCenters (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (P : X.IdealSheafData) (hP : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor P)
    (hI : NonzeroOnComponents P) (hE : InStrictNormalCrossingPosition p ([] : List X.IdealSheafData)) (i : ℕ)
    (hi : i < (principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.length)
    (y : (principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.schemeAt i)
    (hy : IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] (((principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i).base y)) :
    IsInvertibleAt ((principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.center i) y := by
  obtain ⟨U, hxU, m, c, a, -, h2, h3⟩ := StrictNormalCrossingPosition.inStrictNormalCrossingPositionAt_of_boundary p [P] (by simpa using hP) _ (isSimpleNormalCrossingsBoundaryAt_singleton_list P _ hy)
  have hN := isNoetherian_of_locallyOfFiniteType_of_quasiCompact p
  have hcU : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
  have hqc : QuasiCompact (U.ι ≫ p) := quasiCompact_of_compactSpace _
  have hI' : NonzeroOnComponents (P.comap U.ι) := hI.comap_of_isOpenImmersion U.ι
  have hE' := inStrictNormalCrossingPosition_nil (U.ι ≫ p)
  have hpb := isFunctorialPrincipalization_principalizationWithRadicalCenters.smooth_pullback k X p P hI [] hE U.toScheme (U.ι ≫ p) U.ι rfl hI' hE'
  refine isInvertibleAt_center_over_range_of_isOpenImmersion U.ι hpb ?_ i hi y ⟨_, hxU⟩ rfl
  cases ha : a 0 with
  | none =>
    have h4 : P.comap U.ι = ⊤ := h2 0 (by simp) ha
    intro j hj
    rw [center_eq_top_of_ideal_eq_top _ h4 j hj]
    exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top _
  | some t =>
    have h4 : P.comap U.ι = c.coordIdeal {t} := h3 0 (by simp) t ha
    have := c.isEtale
    have := smooth_coordinateProjection k m t
    have hsm : Smooth (c.map ≫ coordinateProjection k m t) := inferInstance
    exact isLocallyGeneratedByNonZeroDivisor_center_comap_line k U.toScheme (U.ι ≫ p) (c.map ≫ coordinateProjection k m t)
      (by rw [Category.assoc, coordinateProjection_comp_affineSpaceFinToSpec, c.comp_struct]) _
      (by rw [Scheme.IdealSheafData.comap_comp, coordSubspaceIdeal_comap_coordinateProjection]; exact h4) hI' hE'

end StalkwisePrincipalCenter

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
