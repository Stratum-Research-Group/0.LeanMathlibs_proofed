import Mathlib
import Desingularization.Statements
import Together.Embedded.PLeaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem snc_isRegularSystemOfParameters_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {n : ℕ} {x : Fin n → R}
    (hx : IsRegularSystemOfParameters R n x) :
    IsRegularSystemOfParameters S n (fun i => e (x i)) := by
  obtain ⟨hspan, hdim⟩ := hx
  refine ⟨?_, ?_⟩
  · have hr : Set.range (fun i => e (x i)) = e '' Set.range x := by
      rw [← Set.range_comp]; rfl
    rw [hr, ← Ideal.map_span, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [hdim, ringKrullDim_eq_of_ringEquiv e]

theorem snc_comap_inv_span_singleton {A B : CommRingCat.{u}} (e : A ≅ B) (a : A) :
    Ideal.comap e.inv.hom (Ideal.span {a}) = Ideal.span {e.hom a} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro h
    simpa using map_dvd e.hom.hom h
  · intro h
    simpa using map_dvd e.inv.hom h

theorem snc_comap_hom_span_singleton {A B : CommRingCat.{u}} (e : A ≅ B) (b : B) :
    Ideal.comap e.hom.hom (Ideal.span {b}) = Ideal.span {e.inv b} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro h
    simpa using map_dvd e.inv.hom h
  · intro h
    simpa using map_dvd e.hom.hom h

theorem snc_mem_image {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g] (U' : Y'.Opens) (y' : Y')
    (hy' : y' ∈ U') : g.base y' ∈ g ''ᵁ U' := by
  have h : y' ∈ g ⁻¹ᵁ (g ''ᵁ U') := by
    rw [Scheme.Hom.preimage_image_eq]
    exact hy'
  exact h

theorem snc_stalkMap_germ_image {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g] (U' : Y'.Opens) (y' : Y')
    (hy' : y' ∈ U') (hmem : g.base y' ∈ g ''ᵁ U') (s : Γ(Y, g ''ᵁ U')) :
    g.stalkMap y' (Y.presheaf.germ (g ''ᵁ U') (g.base y') hmem s) =
      Y'.presheaf.germ U' y' hy' ((g.appIso U').hom s) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appIso_hom, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem snc_isStrictNormalCrossingsAt_comap_iff {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (D : Y.IdealSheafData) (y' : Y') :
    IsStrictNormalCrossingsAt (D.comap g) y' ↔ IsStrictNormalCrossingsAt D (g.base y') := by
  let e : Y.presheaf.stalk (g.base y') ≃+* Y'.presheaf.stalk y' :=
    (asIso (g.stalkMap y')).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨hreg, U', hy', n, f', J, hrsop, hD⟩
    have hreg' : IsRegularLocalRing (Y.presheaf.stalk (g.base y')) := by
      have := hreg; exact IsRegularLocalRing.of_ringEquiv e.symm
    let W : Y.affineOpens := ⟨g ''ᵁ U'.1, U'.2.image_of_isOpenImmersion g⟩
    have hyW : g.base y' ∈ W.1 := snc_mem_image g U'.1 y' hy'
    refine ⟨hreg', W, hyW, n, fun i => (g.appIso U'.1).inv (f' i), J, ?_, ?_⟩
    · have key : (fun i => Y.presheaf.germ W.1 (g.base y') hyW ((g.appIso U'.1).inv (f' i))) =
          fun i => e.symm (Y'.presheaf.germ U'.1 y' hy' (f' i)) := by
        funext i
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        change g.stalkMap y' (Y.presheaf.germ (g ''ᵁ U'.1) (g.base y') hyW _) = _
        rw [snc_stalkMap_germ_image g U'.1 y' hy' hyW]
        simp
      rw [key]
      exact snc_isRegularSystemOfParameters_map_ringEquiv e.symm hrsop
    · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion D g U'
      rw [hD] at h1
      have h2 : D.ideal W = Ideal.comap (g.appIso U'.1).hom.hom (Ideal.span {∏ i ∈ J, f' i}) := by
        rw [h1, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          Ideal.comap_id]
      rw [h2, snc_comap_hom_span_singleton, map_prod]
  · rintro ⟨hreg, U, hy, n, f, J, hrsop, hD⟩
    have hreg' : IsRegularLocalRing (Y'.presheaf.stalk y') := by
      have := hreg; exact IsRegularLocalRing.of_ringEquiv e
    obtain ⟨U', hU'aff, hyU', hU'le⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens
        (show y' ∈ g ⁻¹ᵁ U.1 from hy)
    let W : Y.affineOpens := ⟨g ''ᵁ U', IsAffineOpen.image_of_isOpenImmersion hU'aff g⟩
    have hWU : W ≤ U := by
      rintro _ ⟨a, ha, rfl⟩
      exact hU'le ha
    refine ⟨hreg', ⟨U', hU'aff⟩, hyU', n,
      fun i => (g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)), J, ?_, ?_⟩
    · have key : (fun i => Y'.presheaf.germ U' y' hyU'
            ((g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)))) =
          fun i => e (Y.presheaf.germ U.1 (g.base y') hy (f i)) := by
        funext i
        rw [← snc_stalkMap_germ_image g U' y' hyU' (snc_mem_image g U' y' hyU')]
        change _ = g.stalkMap y' _
        congr 1
        exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
      rw [key]
      exact snc_isRegularSystemOfParameters_map_ringEquiv e hrsop
    · have hDW : D.ideal W = Ideal.span {∏ i ∈ J, Y.presheaf.map (homOfLE hWU).op (f i)} := by
        rw [← D.map_ideal hWU, hD, Ideal.map_span, Set.image_singleton, map_prod]
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      change Ideal.comap _ (D.ideal W) = _
      rw [hDW, snc_comap_inv_span_singleton, map_prod]

theorem snc_comap_vanishingIdeal {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (Z : TopologicalSpace.Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage g.continuous) := by
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    ext1; simp
  have hrad : (Scheme.IdealSheafData.vanishingIdeal Z).radical =
      Scheme.IdealSheafData.vanishingIdeal Z := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, hsupp]
  have hpre : Z.preimage g.continuous = ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support := by
    rw [Scheme.IdealSheafData.support_comap, hsupp]
  rw [hpre, Scheme.IdealSheafData.vanishingIdeal_support]
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    ← Ideal.comap_radical, ← Scheme.IdealSheafData.radical_ideal, hrad]

theorem snc_exists_regularSystemOfParameters (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ (n : ℕ) (x : Fin n → R), IsRegularSystemOfParameters R n x := by
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have hr : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro ha
        exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩
    rw [hr]
    exact hspan
  · rw [hcard]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal

theorem snc_isRegularSystemOfParameters_mul_units {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
    {x : Fin n → R} (v : Fin n → Rˣ) (hx : IsRegularSystemOfParameters R n x) :
    IsRegularSystemOfParameters R n (fun i => x i * v i) := by
  refine ⟨?_, hx.2⟩
  rw [← hx.1]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hxi : x i = (x i * v i) * ↑(v i)⁻¹ := by simp [mul_assoc]
    rw [SetLike.mem_coe, hxi]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem isStrictNormalCrossingsAt_vanishingIdeal_of_not_mem {Y : Scheme.{u}} (B : TopologicalSpace.Closeds Y)
    (y : Y) (hy : y ∉ (B : Set Y)) (hreg : IsRegularLocalRing (Y.presheaf.stalk y)) :
    IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) y := by
  obtain ⟨U, hUaff, hyU, hUB⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ (⟨(B : Set Y)ᶜ, B.isClosed.isOpen_compl⟩ : Y.Opens) from hy)
  let U' : Y.affineOpens := ⟨U, hUaff⟩
  let _ := Y.presheaf.algebra_section_stalk (⟨y, hyU⟩ : U)
  have hloc := hUaff.isLocalization_stalk ⟨y, hyU⟩
  obtain ⟨n, x, hx⟩ := snc_exists_regularSystemOfParameters (Y.presheaf.stalk y)
  have hsurj : ∀ i, ∃ (a : Γ(Y, U)) (s : (hUaff.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl),
      IsLocalization.mk' (Y.presheaf.stalk y) a s = x i := fun i => by
    obtain ⟨⟨a, s⟩, h⟩ :=
      IsLocalization.mk'_surjective (hUaff.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (x i)
    exact ⟨a, s, h⟩
  choose a s has using hsurj
  refine ⟨hreg, U', hyU, n, a, ∅, ?_, ?_⟩
  · have hu : ∀ i, IsUnit (algebraMap Γ(Y, U) (Y.presheaf.stalk y) (s i)) :=
      fun i => IsLocalization.map_units _ (s i)
    have key : (fun i => Y.presheaf.germ U y hyU (a i)) = fun i => x i * (hu i).unit := by
      funext i
      rw [IsUnit.unit_spec, ← has i, IsLocalization.mk'_spec]
      rfl
    change IsRegularSystemOfParameters _ n (fun i => Y.presheaf.germ U y hyU (a i))
    rw [key]
    exact snc_isRegularSystemOfParameters_mul_units _ hx
  · simp only [Finset.prod_empty, Ideal.span_singleton_one,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    convert PrimeSpectrum.vanishingIdeal_empty
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have hmem : U'.2.fromSpec p ∈ (U : Set Y) := by
      rw [← (show Set.range U'.2.fromSpec = U from U'.2.range_fromSpec)]
      exact Set.mem_range_self p
    exact hUB hmem hp

theorem sncChartRestrictsToBasicOpen : SncChartRestrictsToBasicOpen.{u} := by
  intro Y D y U hy n f S hrsop hD t ht
  refine ⟨?_, ?_⟩
  · have hg : (fun i => Y.presheaf.germ (Y.basicOpen t) y ht
          (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op (f i))) =
        fun i => Y.presheaf.germ U.1 y hy (f i) := by
      funext i
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hg]
    exact hrsop
  · rw [← D.map_ideal_basicOpen, hD, Ideal.map_span, Set.image_singleton, map_prod]

theorem sncAtOfEqOnOpen : SncAtOfEqOnOpen.{u} := by
  intro Y B B' V hBB' y hy h
  let y₀ : V.toScheme := ⟨y, hy⟩
  change IsStrictNormalCrossingsAt _ (V.ι.base y₀) at h
  change IsStrictNormalCrossingsAt _ (V.ι.base y₀)
  rw [← snc_isStrictNormalCrossingsAt_comap_iff, snc_comap_vanishingIdeal] at h ⊢
  have hpre : B.preimage V.ι.continuous = B'.preimage V.ι.continuous := by
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    have hx : V.ι.base x ∈ (V : Set Y) := x.2
    constructor
    · intro hxB
      have hm : V.ι.base x ∈ (B : Set Y) ∩ V := ⟨hxB, hx⟩
      rw [hBB'] at hm
      exact hm.1
    · intro hxB
      have hm : V.ι.base x ∈ (B' : Set Y) ∩ V := ⟨hxB, hx⟩
      rw [← hBB'] at hm
      exact hm.1
  rwa [← hpre]

theorem sncAtTransport : SncAtTransport.{u} := by
  intro Y₁ Y φ V hiso B₁ B hBB z hz
  have := hiso
  let z' : (φ ⁻¹ᵁ V).toScheme := ⟨z, hz⟩
  have hcomm : ∀ x, ((φ ∣_ V) ≫ V.ι).base x = φ.base ((φ ⁻¹ᵁ V).ι.base x) := by
    intro x
    rw [morphismRestrict_ι]
    rfl
  have h2 : ((φ ∣_ V) ≫ V.ι).base z' = φ.base z := hcomm z'
  change IsStrictNormalCrossingsAt _ ((φ ⁻¹ᵁ V).ι.base z') ↔ _
  rw [← h2, ← snc_isStrictNormalCrossingsAt_comap_iff, ← snc_isStrictNormalCrossingsAt_comap_iff,
    snc_comap_vanishingIdeal, snc_comap_vanishingIdeal]
  have hpre : B₁.preimage (φ ⁻¹ᵁ V).ι.continuous = B.preimage ((φ ∣_ V) ≫ V.ι).continuous := by
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    rw [hcomm]
    exact hBB _ x.2
  rw [hpre]

end Together.Embedded
