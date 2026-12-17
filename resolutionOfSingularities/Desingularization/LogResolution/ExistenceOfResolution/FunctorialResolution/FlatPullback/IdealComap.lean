import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped nonZeroDivisors

universe u

section

section

variable {X Y : Scheme.{u}}

open Scheme.IdealSheafData in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.comap_ideal_sheaf_of_top_ideal [IsAffine X] [IsAffine Y] (g : X ⟶ Y) (J : Ideal Γ(Y, ⊤)) :
    (ofIdealTop J).comap g = ofIdealTop (J.map g.appTop.hom) := by
  have hpre : IsAffineOpen (g ⁻¹ᵁ (⊤ : Y.Opens)) := by simpa using isAffineOpen_top X
  have e1 : ∀ h : (⊤ : Y.Opens) ≤ ⊤, Y.presheaf.map (homOfLE h).op = 𝟙 _ :=
    fun _ => Y.presheaf.map_id _
  have e2 : ∀ h : g ⁻¹ᵁ (⊤ : Y.Opens) ≤ ⊤, X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    fun _ => X.presheaf.map_id _
  have e3 : ∀ h : (⊤ : X.Opens) ≤ ⊤, X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    fun _ => X.presheaf.map_id _
  refine le_antisymm ?_ ?_
  · rw [← le_map_iff_comap_le]
    apply le_of_isAffine
    rw [ideal_map _ g ⟨⊤, isAffineOpen_top Y⟩ hpre]
    simp only [ofIdealTop_ideal, e1, e2, CommRingCat.hom_id, Ideal.map_id]
    intro x hx
    exact Ideal.mem_comap.2 (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  · apply le_of_isAffine
    simp only [ofIdealTop_ideal, e3, CommRingCat.hom_id, Ideal.map_id]
    rw [Ideal.map_le_iff_le_comap]
    have h1 := le_map_comap (ofIdealTop J) g ⟨⊤, isAffineOpen_top Y⟩
    rw [ideal_map _ g ⟨⊤, isAffineOpen_top Y⟩ hpre] at h1
    simp only [ofIdealTop_ideal, e1, CommRingCat.hom_id, Ideal.map_id] at h1
    exact h1

open Scheme.IdealSheafData in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_ι (J : X.IdealSheafData) (V : X.affineOpens) :
    (J.comap V.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = (J.ideal V).map V.1.topIso.inv.hom := by
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso, Scheme.Opens.topIso_inv,
    ← J.map_ideal' (U := ⟨V.1.ι ''ᵁ ⊤, (isAffineOpen_top V.1.toScheme).image_of_isOpenImmersion V.1.ι⟩)
      (V := V) (eqToHom V.1.ι_image_top).op]
  ext x
  exact Iff.rfl

open Scheme.IdealSheafData in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le (I : Y.IdealSheafData) (q : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 ≤ q ⁻¹ᵁ U.1) : (I.comap q).ideal V = (I.ideal U).map (q.appLE U V h).hom := by
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  have h1 : (I.comap q).comap V.1.ι = (I.comap U.1.ι).comap (q.resLE U V h) := by
    rw [← comap_comp, ← comap_comp, Scheme.Hom.resLE_comp_ι]
  have h2 : I.comap U.1.ι = ofIdealTop ((I.ideal U).map U.1.topIso.inv.hom) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_ι]
    exact ((equivOfIsAffine (X := U.1.toScheme)).symm_apply_apply (I.comap U.1.ι)).symm
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_ι (I.comap q) V
  rw [h1, h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.comap_ideal_sheaf_of_top_ideal, ofIdealTop_ideal] at h3
  have e3 : ∀ h : (⊤ : V.1.toScheme.Opens) ≤ ⊤, V.1.toScheme.presheaf.map (homOfLE h).op = 𝟙 _ :=
    fun _ => V.1.toScheme.presheaf.map_id _
  simp only [e3, CommRingCat.hom_id, Ideal.map_id] at h3
  calc (I.comap q).ideal V = (((I.comap q).ideal V).map V.1.topIso.inv.hom).map V.1.topIso.hom.hom := by
        rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
    _ = (I.ideal U).map (q.appLE U V h).hom := by
        rw [← h3, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
        congr 2
        rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.map_mem_nonZeroDivisors_of_flat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    {r : R} (hr : r ∈ R⁰) : φ r ∈ S⁰ := by
  let _ := φ.toAlgebra
  have : Module.Flat R S := hφ
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hr
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply hreg
  change r • x = r • (0 : S)
  rw [smul_zero, Algebra.smul_def]
  exact hx

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isEffectiveCartier_comap_of_flat (I : Y.IdealSheafData) (q : X ⟶ Y) [Flat q]
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap q) := by
  intro w
  obtain ⟨U, f, hwU, hf, hIU⟩ := hI (q w)
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ q ⁻¹ᵁ U.1 from hwU) (q ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, q.appLE U V hVle f, hwV,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.map_mem_nonZeroDivisors_of_flat _ (q.flat_appLE U.2 hV hVle) hf, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le I q U ⟨V, hV⟩ hVle, hIU, Ideal.map_span, Set.image_singleton]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u} := by
  intro X X' Z π I f _ ⟨hEC, hU⟩
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, ← pullback.condition, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isEffectiveCartier_comap_of_flat _ _ hEC
  · rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨h', hh', huniq⟩ := hU T (g ≫ f) hg
    refine ⟨pullback.lift h' g hh', pullback.lift_snd _ _ _, fun k hk => ?_⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply huniq
      rw [Category.assoc, pullback.condition, ← Category.assoc, hk]
    · rw [pullback.lift_snd, hk]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
