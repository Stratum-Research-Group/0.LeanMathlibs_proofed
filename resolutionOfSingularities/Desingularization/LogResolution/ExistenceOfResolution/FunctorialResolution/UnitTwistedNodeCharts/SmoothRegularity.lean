import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.FlatRegularFibers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothRegularity
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_closed_fiber_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  obtain ⟨U, hU, hfx, -⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (f x))
  obtain ⟨U', hU', hx, e⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ f ⁻¹ᵁ U from hfx)
  have hU1 : IsAffineOpen U := hU
  have hU1' : IsAffineOpen U' := hU'
  let _ : Algebra Γ(Y, U) Γ(X, U') := (f.appLE U U' e).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, U') := f.smooth_appLE hU1 hU1' e
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU1⟩
  set P := hU1'.primeIdealOf ⟨x, hx⟩ with hP
  have hF := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.isRegularLocalRing_fiber_of_smooth (R := Γ(Y, U)) P.asIdeal
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU1'.isLocalization_stalk ⟨x, hx⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, hfx⟩
  have hlocY : IsLocalization.AtPrime (Y.presheaf.stalk (f x))
      (P.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))) := by
    have := hU1.isLocalization_stalk ⟨f x, hfx⟩
    convert this using 2
    exact congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU1 U' hU1' e hx).1)
  let eX := IsLocalization.algEquiv P.asIdeal.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime P.asIdeal)
  have hcomp : (((eX : X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) : _ →+* _).comp
      (f.stalkMap x).hom).comp (algebraMap Γ(Y, U) (Y.presheaf.stalk (f x))) =
      (algebraMap Γ(X, U') (Localization.AtPrime P.asIdeal)).comp (algebraMap Γ(Y, U) Γ(X, U')) := by
    ext r
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv]
    rw [← eX.commutes]
    congr 1
    change (f.stalkMap x).hom (Y.presheaf.germ U (f x) hfx r) =
      X.presheaf.germ U' x hx ((f.appLE U U' e).hom r)
    refine (Scheme.Hom.germ_stalkMap_apply f U x hfx r).trans ?_
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  have hmY : maximalIdeal (Y.presheaf.stalk (f x)) =
      (P.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))).map (algebraMap Γ(Y, U) (Y.presheaf.stalk (f x))) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal _ _).symm
  have hJ : ((P.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, U'))).map (algebraMap Γ(Y, U) Γ(X, U'))).map
      (algebraMap Γ(X, U') (Localization.AtPrime P.asIdeal)) =
      ((maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom).map
        ((eX : X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) : _ →+* _) := by
    rw [hmY, Ideal.map_map, Ideal.map_map, Ideal.map_map, hcomp]
  exact IsRegularLocalRing.of_ringEquiv
    (Ideal.quotientEquiv _ _ (eX : X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) hJ).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_stalk_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y] (x : X)
    (h : IsRegularLocalRing (Y.presheaf.stalk (f x))) : IsRegularLocalRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_closed_fiber_of_smooth f x)).mp h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.stalkMap_not_mem_maximalIdeal_sq_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y] (x : X)
    (h : IsRegularLocalRing (Y.presheaf.stalk (f x))) (t : Y.presheaf.stalk (f x))
    (ht : t ∈ maximalIdeal (Y.presheaf.stalk (f x))) (ht2 : t ∉ maximalIdeal (Y.presheaf.stalk (f x)) ^ 2) :
    f.stalkMap x t ∉ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.not_mem_maximalIdeal_sq_of_flat_regular_fiber (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.regular_closed_fiber_of_smooth f x) ht ht2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.krullDim_stalk_eq_of_flat_of_minimal_in_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [IsLocallyNoetherian Y]
    (x : X) (hmin : ∀ y : X, f y = f x → y ⤳ x → y = x) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have hlo : (maximalIdeal (X.presheaf.stalk x)).LiesOver (maximalIdeal (Y.presheaf.stalk (f x))) :=
    inferInstance
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal (Y.presheaf.stalk (f x)))
    (maximalIdeal (X.presheaf.stalk x))
  set J := (maximalIdeal (Y.presheaf.stalk (f x))).map
    (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) with hJ
  have hJle : J ≤ maximalIdeal (X.presheaf.stalk x) := map_maximalIdeal_le _
  have hQ : ((maximalIdeal (X.presheaf.stalk x)).map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJle)
  have h0 : ((maximalIdeal (X.presheaf.stalk x)).map (Ideal.Quotient.mk J)).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hQ, bot_le⟩, fun q hq hqle => ?_⟩
    obtain ⟨hqP, -⟩ := hq
    have hq'P : (q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.comap_isPrime _ _
    have hJq : J ≤ q.comap (Ideal.Quotient.mk J) := fun b hb => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hb]; exact q.zero_mem
    let z : Spec (X.presheaf.stalk x) := (⟨q.comap (Ideal.Quotient.mk J), hq'P⟩ : PrimeSpectrum (X.presheaf.stalk x))
    have hz1 : X.fromSpecStalk x z ⤳ x := by
      have := (IsLocalRing.specializes_closedPoint (R := X.presheaf.stalk x) z).map (X.fromSpecStalk x).continuous
      rwa [Scheme.fromSpecStalk_closedPoint] at this
    have hcl : PrimeSpectrum.comap (f.stalkMap x).hom z = IsLocalRing.closedPoint (Y.presheaf.stalk (f x)) := by
      ext1
      refine le_antisymm (le_maximalIdeal (Ideal.comap_isPrime _ _).ne_top) ?_
      intro a ha
      exact hJq (Ideal.mem_map_of_mem _ ha)
    have hz2 : f (X.fromSpecStalk x z) = f x := by
      have e1 : (X.fromSpecStalk x ≫ f) z = (Spec.map (f.stalkMap x) ≫ Y.fromSpecStalk (f x)) z := by
        rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e1
      rw [e1, Spec.map_apply, hcl, Scheme.fromSpecStalk_closedPoint]
    have hz := hmin _ hz2 hz1
    have hzc : z = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
      (X.fromSpecStalk x).isEmbedding.injective (by rw [hz, Scheme.fromSpecStalk_closedPoint])
    have hqm : q.comap (Ideal.Quotient.mk J) = maximalIdeal (X.presheaf.stalk x) :=
      congrArg PrimeSpectrum.asIdeal hzc
    rw [← hqm, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [h0, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.SmoothRegularity
