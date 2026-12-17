import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.ClosedImmersionTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SmoothOfRegular
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheorem
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace ClosedSubschemeStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem stalkIdeal_top {X : Scheme.{u}} (y : X) : stalkIdeal (⊤ : X.IdealSheafData) y = ⊤ := by
  obtain ⟨U, hU⟩ := X.exists_affineOpens_mem y
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y U hU, Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.map_top]

theorem spanFinrank_span_range_le {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {n : ℕ}
    (f : Fin n → M) : (Submodule.span S (Set.range f)).spanFinrank ≤ n := by
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem eq_of_le_of_le_add_of_eq_sub {D : WithBot ℕ∞} {a c m : ℕ} (h0 : 0 ≤ D) (h1 : D ≤ (a : WithBot ℕ∞))
    (h2 : (m : WithBot ℕ∞) ≤ D + c) (ha : a = m - c) : D = a := by
  induction D using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe D =>
    induction D using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((a : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at h1'
      exact ENat.natCast_ne_top a (top_le_iff.mp h1')
    | coe d =>
      have h1' : d ≤ a := by exact_mod_cast h1
      have h2' : m ≤ d + c := by
        have : ((m : ℕ) : WithBot ℕ∞) ≤ ((d + c : ℕ) : WithBot ℕ∞) := by
          simpa [← WithBot.coe_add, ← ENat.natCast_add] using h2
        exact_mod_cast this
      have : d = a := by omega
      subst this; rfl

theorem isRegularLocalRing_of_ker_eq_span_regularParameters {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsLocalRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) {m c : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hd : ringKrullDim R = m)
    (τ : Fin c → Fin m) (_hτ : Function.Injective τ)
    (hker : RingHom.ker φ = Ideal.span (Set.range (fun i => z (τ i))))
    (e : Fin (m - c) ≃ {j : Fin m // j ∉ Set.range τ}) :
    IsRegularLocalRing S := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S φ hφ
  have hmax : Ideal.span (Set.range (fun k => φ (z (e k)))) = maximalIdeal S := by
    rw [← map_maximalIdeal_of_surjective φ hφ, ← hz, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨z (e k), ⟨_, rfl⟩, rfl⟩
    · rw [Ideal.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j ∈ Set.range τ
      · obtain ⟨i, rfl⟩ := hj
        have h0 : φ (z (τ i)) = 0 := by
          rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span ⟨i, rfl⟩
        rw [SetLike.mem_coe, h0]; exact Ideal.zero_mem _
      · have he : e (e.symm ⟨j, hj⟩) = ⟨j, hj⟩ := e.apply_symm_apply _
        exact Ideal.subset_span ⟨e.symm ⟨j, hj⟩, by simp only [he]⟩
  have hup : ringKrullDim S ≤ ((m - c : ℕ) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal S).trans ?_
    rw [← hmax]; exact_mod_cast spanFinrank_span_range_le _
  have hJ : RingHom.ker φ ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
  have hlow : (m : WithBot ℕ∞) ≤ ringKrullDim S + c := by
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (RingHom.ker φ) hJ
    rw [hd, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)] at h1
    refine h1.trans ?_
    gcongr
    rw [hker]; exact_mod_cast spanFinrank_span_range_le _
  have hD : ringKrullDim S = (m - c : ℕ) := eq_of_le_of_le_add_of_eq_sub ringKrullDim_nonneg_of_nontrivial hup hlow rfl
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_
  rw [hD, ← hmax]; exact_mod_cast spanFinrank_span_range_le _

theorem isRegularLocalRing_of_ker_eq_isSncIdealFamily_member {O S : Type u} [CommRing O] [IsLocalRing O] [CommRing S] [IsLocalRing S] (φ : O →+* S)
    (hφ : Function.Surjective φ) {ι : Type} (H : ι → Ideal O) (h : IsSncIdealFamily O ⊤ H) (i : ι) (hker : RingHom.ker φ = H i) :
    IsRegularLocalRing S := by
  obtain ⟨hreg, n, z, b, a, hz, hb, ha, h1, h2, -⟩ := h
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => hz.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hb0 : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.1 hb.symm
    have h3 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (mem_maximalIdeal _).1 (hzm k) ((isUnit_pow_iff hk).1 h3)
  have hne : ∃ k, a i k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : H i = ⊤ := by rw [ha i]; simp [hcon]
    exact RingHom.ker_ne_top φ (hker.trans this)
  obtain ⟨k0, hk0⟩ := hne
  have hk1 : a i k0 = 1 := le_antisymm (h1 i k0 (hb0 k0)) (Nat.one_le_iff_ne_zero.2 hk0)
  have hprod : ∏ k, z k ^ a i k = z k0 := by
    rw [Finset.prod_eq_single k0, hk1, pow_one]
    · intro k _ hk
      have : a i k = 0 := by
        by_contra hak
        exact hk (h2 i k k0 (hb0 k) (hb0 k0) hak hk0)
      rw [this, pow_zero]
    · intro hk; exact absurd (Finset.mem_univ k0) hk
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := k0.2; omega⟩
  have hker' : RingHom.ker φ = Ideal.span (Set.range (fun _ : Fin 1 => z k0)) := by
    rw [hker, ha i, hprod, Set.range_const]
  exact isRegularLocalRing_of_ker_eq_span_regularParameters φ hφ z hz.1 hz.2.symm (fun _ : Fin 1 => k0)
    (fun _ _ _ => Subsingleton.elim _ _) hker'
    ((finSuccAboveEquiv k0).trans (Equiv.subtypeEquivRight (fun j => by simp)))

theorem isRegularLocalRing_stalk_of_isSimpleNormalCrossingsBoundaryAt {X : Scheme.{u}} (P : X.IdealSheafData) (h : ∀ x, IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x) (y : P.subscheme) :
    IsRegularLocalRing (P.subscheme.presheaf.stalk y) := by
  have h0 := h (P.subschemeι.base y)
  unfold IsSimpleNormalCrossingsBoundaryAt IsSncAt at h0
  rw [stalkIdeal_top] at h0
  refine isRegularLocalRing_of_ker_eq_isSncIdealFamily_member (P.subschemeι.stalkMap y).hom (P.subschemeι.stalkMap_surjective y) _ h0 (Sum.inl ()) ?_
  rw [ker_stalkMap_eq_stalkIdeal_ker, Scheme.IdealSheafData.ker_subschemeι]
  rfl

theorem eq_of_base_eq_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (w w' : X')
    (hw : f.base w ∉ C.support) (e : f.base w = f.base w') : w = w' := by
  let V : X.Opens := C.support.compl
  have : IsIso (f ∣_ V) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  let g := (f ⁻¹ᵁ V).ι
  have hcomp : g ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm
  have hoi : IsOpenImmersion (g ≫ f) := by rw [hcomp]; infer_instance
  let u : (f ⁻¹ᵁ V).toScheme := ⟨w, hw⟩
  let u' : (f ⁻¹ᵁ V).toScheme := ⟨w', show f.base w' ∉ C.support from e ▸ hw⟩
  have h1 : u = u' := (g ≫ f).isOpenEmbedding.injective (show f.base w = f.base w' from e)
  exact congrArg Subtype.val h1

theorem exists_base_eq_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (x : X)
    (hx : x ∉ C.support) : ∃ w : X', f.base w = x := by
  let V : X.Opens := C.support.compl
  have : IsIso (f ∣_ V) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  have hcomp : (f ⁻¹ᵁ V).ι ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm
  obtain ⟨u, hu⟩ := (f ∣_ V).surjective ⟨x, hx⟩
  refine ⟨(f ⁻¹ᵁ V).ι.base u, ?_⟩
  rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hu]
  rfl

theorem dense_compl_preimage_of_not_support_subset {X : Scheme.{u}} (P : X.IdealSheafData) (hirr : IsIrreducible (P.support : Set X)) (Z : Set X)
    (hZ : IsClosed Z) (hPZ : ¬ (P.support : Set X) ⊆ Z) : Dense ((P.subschemeι.base ⁻¹' Z)ᶜ) := by
  rw [dense_iff_inter_open]
  intro N hN ⟨y, hy⟩
  obtain ⟨N', hN', rfl⟩ := P.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1 hN
  obtain ⟨x, hxP, hxZ⟩ := Set.not_subset.1 hPZ
  have hyP : P.subschemeι.base y ∈ (P.support : Set X) := by rw [← P.range_subschemeι]; exact ⟨y, rfl⟩
  obtain ⟨x', hx'P, hx'N, hx'Z⟩ := hirr.2 N' Zᶜ hN' hZ.isOpen_compl ⟨_, hyP, hy⟩ ⟨x, hxP, hxZ⟩
  rw [← P.range_subschemeι] at hx'P
  obtain ⟨y', rfl⟩ := hx'P
  exact ⟨y', hx'N, hx'Z⟩

theorem range_eq_support_strictTransformReduced {X : Scheme.{u}} (P : X.IdealSheafData) (hirr : IsIrreducible (P.support : Set X))
    [IsReduced P.subscheme] (Z : Set X) (hZ : IsClosed Z) (hPZ : ¬ (P.support : Set X) ⊆ Z) {St W : Scheme.{u}}
    (πt : St ⟶ P.subscheme) (π : W ⟶ X) (j : St ⟶ W) [IsClosedImmersion j] (hsq : j ≫ π = πt ≫ P.subschemeι)
    (a : P.subscheme.IdealSheafData) (b : X.IdealSheafData) (ha : Desingularization.Blowup.IsBlowupAlongIdealSheaf πt a) (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf π b)
    (hsa : P.subschemeι.base '' (a.support : Set P.subscheme) ⊆ Z) (hsb : (b.support : Set X) ⊆ Z) :
    Set.range j.base = ((strictTransformReduced π Z P).support : Set W) := by
  have hpt : ∀ v : St, π.base (j.base v) = P.subschemeι.base (πt.base v) := fun v => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsq]
  unfold strictTransformReduced
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  show Set.range j.base = closure (π.base ⁻¹' ((P.support : Set X) \ Z))
  apply subset_antisymm
  · rintro _ ⟨v, rfl⟩
    have hD : Dense (πt.base ⁻¹' ((P.subschemeι.base ⁻¹' Z)ᶜ)) :=
      Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.DensePreimageBlowup.dense_preimage_of_isBlowupAlongIdealSheaf πt a ha inferInstance _ (dense_compl_preimage_of_not_support_subset P hirr Z hZ hPZ)
    have h1 : j.base v ∈ closure (j.base '' (πt.base ⁻¹' ((P.subschemeι.base ⁻¹' Z)ᶜ))) :=
      image_closure_subset_closure_image j.continuous ⟨v, hD v, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨v', hv', rfl⟩
    refine ⟨?_, ?_⟩
    · show π.base (j.base v') ∈ (P.support : Set X)
      rw [hpt, ← P.range_subschemeι]; exact ⟨_, rfl⟩
    · show π.base (j.base v') ∉ Z
      rw [hpt]; exact hv'
  · refine closure_minimal ?_ j.isClosedEmbedding.isClosed_range
    rintro w ⟨hwP, hwZ⟩
    have hwP' : π.base w ∈ (P.support : Set X) := hwP
    rw [← P.range_subschemeι] at hwP'
    obtain ⟨y, hy⟩ := hwP'
    have hya : y ∉ a.support := fun hc => hwZ (hsa ⟨y, hc, hy⟩)
    obtain ⟨v, hv⟩ := exists_base_eq_of_not_mem_support ha y hya
    refine ⟨v, (eq_of_base_eq_of_not_mem_support hb w (j.base v) (fun hc => hwZ (hsb hc)) ?_).symm⟩
    rw [hpt, hv]; exact hy.symm

end ClosedSubschemeStrictTransform

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
