import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.GoodPoints
import Together.Embedded.DilatationReady.Algebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.DilatationStalks

open Desingularization

theorem germ_stalkMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (x : X) (hx : x ∈ V) (hfx : f x ∈ U) :
    Y.presheaf.germ U (f x) hfx ≫ f.stalkMap x = f.appLE U V e ≫ X.presheaf.germ V x hx := by
  rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]

theorem germ_stalkMap_appLE_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (x : X) (hx : x ∈ V) (hfx : f x ∈ U) (a : Γ(Y, U)) :
    f.stalkMap x (Y.presheaf.germ U (f x) hfx a) = X.presheaf.germ V x hx (f.appLE U V e a) := by
  rw [← CommRingCat.comp_apply, germ_stalkMap_appLE f U V e x hx hfx, CommRingCat.comp_apply]

theorem idealAt_comap {X Y : Scheme.{u}} (f : X ⟶ Y) (K : Y.IdealSheafData) (x : X) :
    idealAt (K.comap f) x = (idealAt K (f x)).map (f.stalkMap x).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
  rw [Together.Embedded.idealAt_eq_map_germ (K.comap f) ⟨V, hV⟩ x hxV,
    Together.Embedded.idealAt_eq_map_germ K ⟨U, hU⟩ (f x) hxU,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE K f ⟨U, hU⟩ ⟨V, hV⟩ hVU, Ideal.map_map, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  exact congrArg CommRingCat.Hom.hom (germ_stalkMap_appLE f U V hVU x hxV hxU).symm

theorem ker_eq_vanishingIdeal {Y M : Scheme.{u}} (j : Y ⟶ M) [IsClosedImmersion j] [IsReduced Y]
    (C : Closeds M) (hC : (C : Set M) = Set.range j) :
    j.ker = Scheme.IdealSheafData.vanishingIdeal C := by
  have hsup : j.ker.support = C := by
    ext1
    rw [Scheme.Hom.support_ker, hC, j.isClosedEmbedding.isClosed_range.closure_eq]
  rw [← hsup, Scheme.IdealSheafData.vanishingIdeal_support]
  refine le_antisymm (Scheme.IdealSheafData.le_radical _) ?_
  intro U a ha
  obtain ⟨n, hn⟩ := ha
  change a ∈ j.ker.ideal U
  rw [Scheme.Hom.ker_apply] at hn ⊢
  rw [RingHom.mem_ker] at hn ⊢
  rw [map_pow] at hn
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem ker_stalkMap_eq_idealAt {Y M : Scheme.{u}} (j : Y ⟶ M) [IsClosedImmersion j] [IsReduced Y]
    (C : Closeds M) (hC : (C : Set M) = Set.range j) (y : Y) :
    RingHom.ker (j.stalkMap y).hom = idealAt (Scheme.IdealSheafData.vanishingIdeal C) (j y) := by
  set K := Scheme.IdealSheafData.vanishingIdeal C with hKdef
  have hK : j.ker = K := ker_eq_vanishingIdeal j C hC
  have hH : K.subschemeι.ker ≤ j.ker := by rw [Scheme.IdealSheafData.ker_subschemeι, hK]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ≫ K.subschemeι = j := ⟨_, IsClosedImmersion.lift_fac K.subschemeι j hH⟩
  have : IsIso ℓ := IsClosedImmersion.isIso_of_ker_eq j K.subschemeι ℓ hℓ
    (by rw [hK, Scheme.IdealSheafData.ker_subschemeι])
  subst hℓ
  have hy : (ℓ ≫ K.subschemeι) y = K.subschemeι (ℓ y) := rfl
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (K.subschemeι (ℓ y))) isOpen_univ
  have hzU : K.subschemeι (ℓ y) ∈ U := hxU
  have h1 : RingHom.ker (K.subschemeι.stalkMap (ℓ y)).hom = idealAt K (K.subschemeι (ℓ y)) := by
    rw [Together.Embedded.idealAt_eq_map_germ K ⟨U, hU⟩ _ hzU]
    exact Together.Embedded.GoodPoints.ker_stalkMap_subschemeι (X := C) (ℓ y) ⟨U, hU⟩ hzU
  have e := Scheme.Hom.stalkMap_comp ℓ K.subschemeι y
  erw [e, CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (ℓ.stalkMap y)).1]
  exact h1

theorem germ_mem_idealAt_spread {Y : Scheme.{u}} (K : Y.IdealSheafData) (W : Y.affineOpens) (y : Y)
    (hy : y ∈ W.1) (r : Γ(Y, W.1)) (hr : Y.presheaf.germ W.1 y hy r ∈ idealAt K y) :
    ∃ e : Γ(Y, W.1), y ∈ Y.basicOpen e ∧ ∀ (y' : Y) (hy' : y' ∈ W.1), y' ∈ Y.basicOpen e →
      Y.presheaf.germ W.1 y' hy' r ∈ idealAt K y' := by
  let := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : W.1)
  have := W.2.isLocalization_stalk ⟨y, hy⟩
  rw [Together.Embedded.idealAt_eq_map_germ K W y hy] at hr
  obtain ⟨e, he, hspread⟩ := Together.Embedded.DilatationAlg.exists_spread_mem (K.ideal W)
    (W.2.primeIdealOf ⟨y, hy⟩).asIdeal (Y.presheaf.stalk y) r hr
  refine ⟨e, ?_, fun y' hy' hye => ?_⟩
  · rw [Scheme.mem_basicOpen _ _ _ hy]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ e).mpr he
  · let := Y.presheaf.algebra_section_stalk (⟨y', hy'⟩ : W.1)
    have := W.2.isLocalization_stalk ⟨y', hy'⟩
    rw [Together.Embedded.idealAt_eq_map_germ K W y' hy']
    refine hspread (W.2.primeIdealOf ⟨y', hy'⟩).asIdeal ?_ (Y.presheaf.stalk y')
    rw [Scheme.mem_basicOpen _ _ _ hy'] at hye
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y') _ e).mp hye

theorem germ_sat_spread {Y : Scheme.{u}} [IsLocallyNoetherian Y] (W : Y.affineOpens) (y : Y) (hy : y ∈ W.1)
    (F S : Γ(Y, W.1)) (h : ℕ)
    (hC : ∀ (n : ℕ) (g : Y.presheaf.stalk y), g * Y.presheaf.germ W.1 y hy S ^ n ∈
        Ideal.span {Y.presheaf.germ W.1 y hy F} →
      Y.presheaf.germ W.1 y hy S ^ h * g ∈ Ideal.span {Y.presheaf.germ W.1 y hy F}) :
    ∃ e : Γ(Y, W.1), y ∈ Y.basicOpen e ∧ ∀ (y' : Y) (hy' : y' ∈ W.1), y' ∈ Y.basicOpen e →
      ∀ (n : ℕ) (g : Y.presheaf.stalk y'), g * Y.presheaf.germ W.1 y' hy' S ^ n ∈
          Ideal.span {Y.presheaf.germ W.1 y' hy' F} →
        Y.presheaf.germ W.1 y' hy' S ^ h * g ∈ Ideal.span {Y.presheaf.germ W.1 y' hy' F} := by
  haveI : IsNoetherianRing Γ(Y, W.1) := IsLocallyNoetherian.component_noetherian W
  let := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : W.1)
  have := W.2.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨e, he, hspread⟩ := Together.Embedded.DilatationAlg.exists_spread_sat F S h
    (W.2.primeIdealOf ⟨y, hy⟩).asIdeal (Y.presheaf.stalk y) hC
  refine ⟨e, ?_, fun y' hy' hye => ?_⟩
  · rw [Scheme.mem_basicOpen _ _ _ hy]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ e).mpr he
  · let := Y.presheaf.algebra_section_stalk (⟨y', hy'⟩ : W.1)
    have := W.2.isLocalization_stalk ⟨y', hy'⟩
    rw [Scheme.mem_basicOpen _ _ _ hy'] at hye
    exact hspread (W.2.primeIdealOf ⟨y', hy'⟩).asIdeal
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y') _ e).mp hye)
      (Y.presheaf.stalk y')

end Together.Embedded.DilatationStalks
