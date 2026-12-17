import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

noncomputable def fractionRingToSections (V : (Spec (CommRingCat.of (FractionRing A))).Opens) :
    FractionRing A →+* Γ(Spec (CommRingCat.of (FractionRing A)), V) :=
  ((Spec (CommRingCat.of (FractionRing A))).presheaf.map (homOfLE le_top).op).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom

theorem app_map_eq_fractionRingToSections {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U V : S.Opens) (h : V ≤ U)
    (pre : η ⁻¹ᵁ U = ⊤) (y : Γ(S, U)) :
    (η.app V).hom ((S.presheaf.map (homOfLE h).op).hom y) = fractionRingToSections (η ⁻¹ᵁ V) (genericSection η U pre y) := by
  simp only [fractionRingToSections, genericSection, RingHom.comp_apply]
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  rw [← RingHom.comp_apply (Scheme.ΓSpecIso _).inv.hom, ← CommRingCat.hom_comp, Iso.hom_inv_id,
    CommRingCat.hom_id, RingHom.id_apply]
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]

private lemma fractionRingToSections_basicOpen_eq_zero {S : Scheme.{u}}
    (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U : S.Opens) (pre : η ⁻¹ᵁ U = ⊤) (f : Γ(S, U))
    (k : FractionRing A) (hk : fractionRingToSections (η ⁻¹ᵁ S.basicOpen f) k = 0) :
    ∃ m : ℕ, genericSection η U pre f ^ m * k = 0 := by
  let X := Spec (CommRingCat.of (FractionRing A))
  let t : Γ(X, ⊤) := (η.appLE U ⊤ pre.ge).hom f
  have e : η ⁻¹ᵁ S.basicOpen f = X.basicOpen t := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  letI := (X.presheaf.map (homOfLE (le_top : η ⁻¹ᵁ S.basicOpen f ≤ ⊤)).op).hom.toAlgebra
  haveI := (isAffineOpen_top X).isLocalization_of_eq_basicOpen t (homOfLE le_top) e
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers t) Γ(X, η ⁻¹ᵁ S.basicOpen f)
      ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom k)).mp hk
  refine ⟨m, ?_⟩
  have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom.hom hm
  have hk' : (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom k) = k := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
      RingHom.id_apply]
  rw [map_mul, map_pow, hk', map_zero] at h2
  exact h2

theorem app_basicOpen_injective {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U : S.affineOpens)
    (pre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (hinj : Function.Injective (genericSection η U pre)) (f : Γ(S, U)) :
    Function.Injective (η.app (S.basicOpen f)).hom := by
  have key : ∀ y : Γ(S, U),
      (η.app (S.basicOpen f)).hom ((S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom y) = 0 →
        ∃ m : ℕ, f ^ m * y = 0 := by
    intro y hy
    rw [app_map_eq_fractionRingToSections η U (S.basicOpen f) (S.basicOpen_le f) pre y] at hy
    obtain ⟨m, hm⟩ := fractionRingToSections_basicOpen_eq_zero η U pre f _ hy
    exact ⟨m, hinj (by rw [map_mul, map_pow, hm, map_zero])⟩
  haveI := U.2.isLocalization_basicOpen f
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
  have h1 : (η.app (S.basicOpen f)).hom (algebraMap Γ(S, U) Γ(S, S.basicOpen f) y) = 0 := by
    rw [← IsLocalization.mk'_spec (S := Γ(S, S.basicOpen f)) y s, map_mul, hz, zero_mul]
  obtain ⟨m, hm⟩ := key y h1
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨f ^ m, m, rfl⟩, hm⟩

theorem ideal_map_le_of_span_eq {S : Scheme.{u}} {ι : Type u} (D : FractionFieldAffineCover A S ι) (n : ι → ℕ) (G : ∀ i, Fin (n i) → FractionRing A)
    (hG : ∀ i l, G i l ∈ D.ring i) (i j : ι)
    (hc' : Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G i)) =
      Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G j)))
    (W : S.Opens) (hWi : W ≤ (D.chartOpen i : S.Opens)) (hWj : W ≤ (D.chartOpen j : S.Opens))
    (hinjW : Function.Injective (D.genericPoint.app W).hom) :
    (Ideal.span (genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) ⁻¹' Set.range (G i))).map (S.presheaf.map (homOfLE hWi).op).hom ≤
      (Ideal.span (genericSection D.genericPoint (D.chartOpen j) (D.preimage_chartOpen j) ⁻¹' Set.range (G j))).map (S.presheaf.map (homOfLE hWj).op).hom := by
  let Φ := fractionRingToSections (A := A) (D.genericPoint ⁻¹ᵁ W)
  let ρ := (D.genericPoint.app W).hom
  have hres : ∀ (k : ι) (y : Γ(S, D.chartOpen k)) (hW : W ≤ (D.chartOpen k : S.Opens)),
      ρ ((S.presheaf.map (homOfLE hW).op).hom y) =
        Φ (genericSection D.genericPoint (D.chartOpen k) (D.preimage_chartOpen k) y) :=
    fun k y hW => app_map_eq_fractionRingToSections _ _ _ hW _ y
  have hlift : ∀ (k : ι) (hW : W ≤ (D.chartOpen k : S.Opens)) (x : FractionRing A), x ∈ D.ring k →
      ∃ s : Γ(S, W), ρ s = Φ x := by
    intro k hW x hx
    obtain ⟨y, hy⟩ := (D.mem_ring_iff k x).mp hx
    exact ⟨_, (hres k y hW).trans (congrArg Φ hy)⟩
  have hR : ∀ c ∈ Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j),
      ∃ s : Γ(S, W), ρ s = Φ c := by
    intro c hc
    let T : Subalgebra A (FractionRing A) :=
      { carrier := {x | ∃ s : Γ(S, W), ρ s = Φ x}
        mul_mem' := by
          rintro a b ⟨s, hs⟩ ⟨s', hs'⟩
          exact ⟨s * s', by rw [map_mul, map_mul, hs, hs']⟩
        add_mem' := by
          rintro a b ⟨s, hs⟩ ⟨s', hs'⟩
          exact ⟨s + s', by rw [map_add, map_add, hs, hs']⟩
        algebraMap_mem' := fun a => hlift i hWi _ ((D.ring i).algebraMap_mem a) }
    have hsub : (D.ring i : Set (FractionRing A)) ∪ D.ring j ⊆ T := by
      rintro x (hx | hx)
      · exact hlift i hWi x hx
      · exact hlift j hWj x hx
    exact Algebra.adjoin_le hsub hc
  have hspan : ∀ x ∈ Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j))
      (Set.range (G j)), ∃ s ∈ (Ideal.span (genericSection D.genericPoint (D.chartOpen j)
        (D.preimage_chartOpen j) ⁻¹' Set.range (G j))).map (S.presheaf.map (homOfLE hWj).op).hom,
        ρ s = Φ x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨y, hy⟩ := (D.mem_ring_iff j _).mp (hG j m)
      exact ⟨_, Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, hy.symm⟩),
        (hres j y hWj).trans (congrArg Φ hy)⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨s, hs, e⟩ := hx
      obtain ⟨s', hs', e'⟩ := hx'
      exact ⟨s + s', add_mem hs hs', by rw [map_add, map_add, e, e']⟩
    | smul c x _ hx =>
      obtain ⟨s, hs, e⟩ := hx
      obtain ⟨t, ht⟩ := hR c c.2
      exact ⟨t * s, Ideal.mul_mem_left _ _ hs,
        by rw [map_mul, ht, e, Subalgebra.smul_def, smul_eq_mul, map_mul]⟩
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  rintro x ⟨l, hl⟩
  have hx : genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) x ∈
      Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j))
        (Set.range (G j)) := by
    rw [← hc']
    exact Submodule.subset_span ⟨l, hl⟩
  obtain ⟨s, hs, e⟩ := hspan _ hx
  have hxs : (S.presheaf.map (homOfLE hWi).op).hom x = s := hinjW ((hres i x hWi).trans e.symm)
  rw [SetLike.mem_coe, Ideal.mem_comap, hxs]
  exact hs

theorem ideal_map_eq_of_span_eq {S : Scheme.{u}} {ι : Type u} (D : FractionFieldAffineCover A S ι) (n : ι → ℕ) (G : ∀ i, Fin (n i) → FractionRing A)
    (hG : ∀ i l, G i l ∈ D.ring i)
    (hc : ∀ i j, Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G i)) =
      Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G j)))
    (i j : ι) (f : Γ(S, D.chartOpen i)) (g : Γ(S, D.chartOpen j)) (hfg : S.basicOpen f = S.basicOpen g)
    (hle : S.basicOpen f ≤ (D.chartOpen j : S.Opens)) :
    (Ideal.span (genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) ⁻¹' Set.range (G i))).map
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom =
      (Ideal.span (genericSection D.genericPoint (D.chartOpen j) (D.preimage_chartOpen j) ⁻¹' Set.range (G j))).map
        (S.presheaf.map (homOfLE hle).op).hom := by
  have hinj := app_basicOpen_injective D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i)
    (D.inj i) f
  exact le_antisymm
    (ideal_map_le_of_span_eq D n G hG i j (hc i j) _ (S.basicOpen_le f) hle hinj)
    (ideal_map_le_of_span_eq D n G hG j i (hc j i) _ hle (S.basicOpen_le f) hinj)

end Desingularization.FunctorialResolution.BlowupTowerSchemes
