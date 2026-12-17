import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossingsOpenImmersion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace DisjointUnionCover

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  rw [iSup_subtype']
  rfl

theorem isRegularParameterSystem_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (v : Fin n → R)
    (hv : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n v) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem S n (fun i => e (v i)) := by
  refine ⟨?_, ?_⟩
  · rw [show (Set.range fun i => e (v i)) = (e : R →+* S) '' Set.range v from
      (Set.range_comp _ _), ← Ideal.map_span, hv.1]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [hv.2]
    exact ringKrullDim_eq_of_ringEquiv e

theorem isStrictNormalCrossingsFamilyAt_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {q q' : ℕ}
    (L : Fin q → TopologicalSpace.Closeds X) (L' : Fin q' → TopologicalSpace.Closeds U) (x : U)
    (R : Fin q → Fin q' → Prop)
    (hR : ∀ k, j.base x ∈ (L k : Set X) → ∃ k', R k k')
    (hRpre : ∀ k k', R k k' → (L' k' : Set U) = j.base ⁻¹' (L k : Set X))
    (hRinj : ∀ k₁ k₂ k', R k₁ k' → R k₂ k' → k₁ = k₂)
    (h : IsStrictNormalCrossingsFamilyAt U L' x) : IsStrictNormalCrossingsFamilyAt X L (j.base x) := by
  obtain ⟨hreg, n, r, e, hr, hid⟩ := h
  have : IsIso (j.stalkMap x) := inferInstance
  let τ : X.presheaf.stalk (j.base x) ≃+* U.presheaf.stalk x :=
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  have hτ : ∀ a, τ a = (j.stalkMap x).hom a := fun _ => rfl
  choose f hf using fun k : {k : Fin q // j.base x ∈ (L k : Set X)} => hR k.1 k.2
  have hmem : ∀ k : {k : Fin q // j.base x ∈ (L k : Set X)}, x ∈ (L' (f k) : Set U) := by
    intro k
    rw [hRpre _ _ (hf k)]
    exact k.2
  let g : {k : Fin q // j.base x ∈ (L k : Set X)} → {k' : Fin q' // x ∈ L' k'} :=
    fun k => ⟨f k, hmem k⟩
  have hg : Function.Injective g := by
    intro a b hab
    have : f a = f b := congrArg Subtype.val hab
    exact Subtype.ext (hRinj a.1 b.1 (f a) (hf a) (this ▸ hf b))
  refine ⟨IsRegularLocalRing.of_ringEquiv τ.symm, n, fun i => τ.symm (r i),
    (Function.Embedding.mk g hg).trans e, isRegularParameterSystem_map_ringEquiv τ.symm n r hr, ?_⟩
  intro k
  have h1 := hid (g k)
  have hcomap : (Scheme.IdealSheafData.vanishingIdeal (L k.1)).comap j =
      Scheme.IdealSheafData.vanishingIdeal (L' (f k)) :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.comap_vanishingIdeal_of_isOpenImmersion_of_coe_eq j (L k.1) (L' (f k))
      (hRpre _ _ (hf k))
  rw [stalkIdeal_eq_hironakaStalkIdeal] at h1 ⊢
  change Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L' (f k))) x = _ at h1
  rw [← hcomap, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap] at h1
  have h2 : Ideal.map (τ.symm : U.presheaf.stalk x →+* X.presheaf.stalk (j.base x))
      (Ideal.map (j.stalkMap x).hom
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L k.1)) (j.base x)))
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L k.1)) (j.base x) := by
    rw [Ideal.map_map]
    have : (τ.symm : U.presheaf.stalk x →+* X.presheaf.stalk (j.base x)).comp (j.stalkMap x).hom =
        RingHom.id _ := by
      ext a
      simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.coe_toRingHom]
      rw [← hτ, τ.symm_apply_apply]
    rw [this, Ideal.map_id]
  rw [← h2, h1, Ideal.map_span, Set.image_singleton]
  rfl

theorem closure_diff_diff {α : Type*} [TopologicalSpace α] {T Z : Set α} (hT : IsClosed T) :
    closure (T \ Z) \ Z = T \ Z :=
  Set.Subset.antisymm (fun _ hx => ⟨closure_minimal Set.sdiff_subset hT hx.1, hx.2⟩)
    (fun _ hx => ⟨subset_closure hx, hx.2⟩)

theorem isClosed_image_sigmaι {ι : Type u} (W : ι → Scheme.{u}) (i : ι) {C : Set (W i)}
    (hC : IsClosed C) :
    IsClosed ((Sigma.ι W i).base '' C) := by
  have : (Sigma.ι W i).base '' C = sigmaMk W '' (Sigma.mk i '' C) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [sigmaMk_mk]
  rw [this]
  exact (sigmaMk W).isClosedMap _ (Topology.IsClosedEmbedding.sigmaMk.isClosedMap _ hC)

theorem sigma_mk_eq_of_sigmaι_base_eq {ι : Type u} (W : ι → Scheme.{u}) {i i' : ι} {x : W i} {y : W i'}
    (h : (Sigma.ι W i).base x = (Sigma.ι W i').base y) :
    (Sigma.mk i x : Σ i, W i) = Sigma.mk i' y :=
  (sigmaι_eq_iff W i i' x y).mp h

theorem exists_sigmaι_base_eq {ι : Type u} (W : ι → Scheme.{u}) (y : (∐ W : Scheme.{u})) :
    ∃ i w, (Sigma.ι W i).base w = y := by
  obtain ⟨⟨i, w⟩, rfl⟩ := (sigmaMk W).surjective y
  exact ⟨i, w, (sigmaMk_mk W i w).symm⟩

theorem sigma_eq_of_fin_cast_eq {ι : Type u} {q : ι → ℕ} {i : ι} (s t : Σ i, Fin (q i)) (h1 : s.1 = i)
    (h2 : t.1 = i)
    (h : Fin.cast (congrArg q h1) s.2 = Fin.cast (congrArg q h2) t.2) : s = t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  simp only at h1 h2
  subst h1
  subst h2
  simp only [Fin.cast_eq_self] at h
  rw [h]

theorem mem_image_sigmaι {ι : Type u} (W : ι → Scheme.{u}) {q : ι → ℕ}
    (V : ∀ i, Fin (q i) → Set (W i))
    (i : ι) (w : W i) (s : Σ i, Fin (q i)) :
    (Sigma.ι W i).base w ∈ (Sigma.ι W s.1).base '' V s.1 s.2 ↔
      ∃ h : s.1 = i, w ∈ V i (Fin.cast (congrArg q h) s.2) := by
  obtain ⟨a, b⟩ := s
  constructor
  · rintro ⟨w', hw', he⟩
    have he' := sigma_mk_eq_of_sigmaι_base_eq W he
    obtain ⟨rfl, he''⟩ := Sigma.mk.inj he'
    obtain rfl := eq_of_heq he''
    exact ⟨rfl, by simpa using hw'⟩
  · rintro ⟨h, hw⟩
    simp only at h
    subst h
    exact ⟨w, by simpa using hw, rfl⟩

end DisjointUnionCover

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.DisjointUnionCover in
theorem normalCrossingsStrictTransformsOfNormalization : NormalCrossingsStrictTransformsOfNormalization.{u} := by
  intro Y _ ι _ X ν W ρ MM Z m D _ _ _ _ hlog
  choose q V hVirr hVun hVsnc using hlog
  have hc : ∀ i w, (Sigma.desc fun i => ρ i ≫ ν i).base ((Sigma.ι W i).base w) =
      (ν i).base ((ρ i).base w) := by
    intro i w
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, Scheme.Hom.comp_apply]
  have hinj : ∀ i, Function.Injective (Sigma.ι W i).base :=
    fun i => (Sigma.ι W i).isOpenEmbedding.injective
  let N := Nat.card (Σ i, Fin (q i))
  let eqv : Fin N ≃ (Σ i, Fin (q i)) := (Finite.equivFin (Σ i, Fin (q i))).symm
  let VB : Fin N → TopologicalSpace.Closeds (∐ W : Scheme.{u}) := fun k =>
    ⟨(Sigma.ι W (eqv k).1).base '' (V (eqv k).1 (eqv k).2 : Set _),
      isClosed_image_sigmaι W _ (V (eqv k).1 (eqv k).2).2⟩
  refine ⟨N, VB, fun k => (hVirr _ _).image _ (Sigma.ι W _).continuous.continuousOn, ?_, ?_⟩
  · ext y
    obtain ⟨i, w, rfl⟩ := exists_sigmaι_base_eq W y
    have hz : (Sigma.ι W i).base w ∈ (Sigma.desc fun i => ρ i ≫ ν i).base ⁻¹' (Z : Set Y) ↔
        w ∈ ⋃ j, (V i j : Set (W i)) := by
      rw [hVun i, Set.mem_preimage, hc]
      rfl
    rw [hz, Set.mem_iUnion, Set.mem_iUnion]
    simp only [VB, TopologicalSpace.Closeds.coe_mk]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨h, hw⟩ := (mem_image_sigmaι W (fun i j => (V i j : Set (W i))) i w (eqv k)).mp hk
      exact ⟨_, hw⟩
    · rintro ⟨j, hj⟩
      refine ⟨eqv.symm ⟨i, j⟩, ?_⟩
      have he : eqv (eqv.symm ⟨i, j⟩) = ⟨i, j⟩ := eqv.apply_symm_apply _
      rw [he]
      exact ⟨w, hj, rfl⟩
  · intro y
    obtain ⟨i, w, rfl⟩ := exists_sigmaι_base_eq W y
    refine isStrictNormalCrossingsFamilyAt_of_isOpenImmersion (Sigma.ι W i) _ _ w
      (fun k k' => (∃ k0 : Fin N, ∃ h : (eqv k0).1 = i, k = Fin.castAdd m k0 ∧
          k' = Fin.castAdd m (Fin.cast (congrArg q h) (eqv k0).2)) ∨
        (∃ jj : Fin m, k = Fin.natAdd N jj ∧ k' = Fin.natAdd (q i) jj)) ?_ ?_ ?_ (hVsnc i w)
    · intro k hk
      induction k using Fin.addCases with
      | left k0 =>
        rw [Fin.append_left] at hk
        obtain ⟨h, -⟩ :=
          (mem_image_sigmaι W (fun i j => (V i j : Set (W i))) i w (eqv k0)).mp hk
        exact ⟨_, Or.inl ⟨k0, h, rfl, rfl⟩⟩
      | right jj => exact ⟨_, Or.inr ⟨jj, rfl, rfl⟩⟩
    · rintro k k' (⟨k0, h, rfl, rfl⟩ | ⟨jj, rfl, rfl⟩)
      · rw [Fin.append_left, Fin.append_left]
        change _ = (Sigma.ι W i).base ⁻¹'
          ((Sigma.ι W (eqv k0).1).base '' (V (eqv k0).1 (eqv k0).2 : Set _))
        generalize eqv k0 = s at h ⊢
        obtain ⟨a, b⟩ := s
        simp only at h
        subst h
        simp only [Fin.cast_eq_self]
        exact ((hinj a).preimage_image _).symm
      · rw [Fin.append_right, Fin.append_right]
        simp only [strictTransforms, strictTransform, TopologicalSpace.Closeds.coe_mk]
        rw [(Sigma.ι W i).isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
          (Sigma.ι W i).continuous, Set.preimage_sdiff (ν i).base,
          closure_diff_diff (T := (ν i).base ⁻¹' (D jj : Set Y))
            ((D jj).isClosed.preimage (ν i).continuous)]
        congr 1
        ext w'
        simp only [Set.mem_preimage, Set.mem_sdiff, hc]
    · rintro k₁ k₂ k' (⟨a, ha, rfl, rfl⟩ | ⟨jj, rfl, rfl⟩) (⟨b, hb, rfl, h⟩ | ⟨jj', rfl, h⟩)
      · rw [Fin.castAdd_inj] at h
        rw [eqv.injective (sigma_eq_of_fin_cast_eq _ _ ha hb h)]
      · have h' := congrArg Fin.val h
        have := (Fin.cast (congrArg q ha) (eqv a).2).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        exfalso; omega
      · have h' := congrArg Fin.val h
        have := (Fin.cast (congrArg q hb) (eqv b).2).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        exfalso; omega
      · rw [Fin.natAdd_inj] at h
        rw [h]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
