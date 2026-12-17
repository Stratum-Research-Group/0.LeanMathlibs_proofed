import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.PullbackToAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_pow_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (J : Ideal B) (n : ℕ) :
    (J ^ n).comap (e : A →+* B) = (J.comap (e : A →+* B)) ^ n := by
  change Ideal.comap e (J ^ n) = (Ideal.comap e J) ^ n
  rw [← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.comap_pow_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (n : ℕ) : (I ^ n).comap f = (I.comap f) ^ n := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_pow_ringEquiv (f.appIso U).symm.commRingCatIsoToRingEquiv _ n

section

variable {P Y : Scheme.{u}} (ι : P ⟶ Y) [IsOpenImmersion ι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.map_homOfLE_appLE (V : Y.Opens) (V' : P.Opens) (e : V' ≤ ι ⁻¹ᵁ V) (W' : P.Opens) (h : W' ≤ V')
    (s : Γ(Y, V)) :
    P.presheaf.map (homOfLE h).op (ι.appLE V V' e s) = ι.appLE V W' (h.trans e) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_inv_appLE (V : Y.Opens) (W' : P.Opens) (e : W' ≤ ι ⁻¹ᵁ V) (h : ι ''ᵁ W' ≤ V) (s : Γ(Y, V)) :
    (ι.appIso W').inv (ι.appLE V W' e s) = Y.presheaf.map (homOfLE h).op s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_appIso_inv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appLE_mem_idealSections_comap (I : Y.IdealSheafData) (V : Y.Opens) (V' : P.Opens) (e : V' ≤ ι ⁻¹ᵁ V) (s : Γ(Y, V))
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) : ι.appLE V V' e s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I.comap ι) V' := by
  intro W' hW'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.map_homOfLE_appLE, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_inv_appLE ι V W' _ ((ι.image_mono (hW'.trans e)).trans (ι.image_preimage_le V))]
  exact hs ⟨ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion ι⟩ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_hom_map_homOfLE (V : Y.Opens) (W' : P.Opens) (e : W' ≤ ι ⁻¹ᵁ V) (h : ι ''ᵁ W' ≤ V) (s : Γ(Y, V)) :
    (ι.appIso W').hom (Y.presheaf.map (homOfLE h).op s) = ι.appLE V W' e s := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_inv_appLE ι V W' e h s, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_span_singleton_iso {A B : CommRingCat.{u}} (e : A ≅ B) (y : A) :
    (Ideal.span {y}).comap e.inv.hom = Ideal.span {e.hom y} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro h
    have := map_dvd e.hom.hom h
    rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at this
  · intro h
    have := map_dvd e.inv.hom h
    rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_comap_iso {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    (K.comap e.inv.hom).comap e.hom.hom = K := by
  rw [Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.comap_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.eq_span_of_comap_eq_span {W' : P.Opens} {K : Ideal Γ(Y, ι ''ᵁ W')} {z : Γ(P, W')}
    (h : K.comap (ι.appIso W').inv.hom = Ideal.span {z}) : K = Ideal.span {(ι.appIso W').inv z} := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_comap_iso (ι.appIso W') K, h]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_span_singleton_iso (ι.appIso W').symm z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_span_singleton_appIso {W' : P.Opens} (y : Γ(Y, ι ''ᵁ W')) :
    (Ideal.span {y}).comap (ι.appIso W').inv.hom = Ideal.span {(ι.appIso W').hom y} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_span_singleton_iso (ι.appIso W') y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.nonvanishingLocus_comap (I : Y.IdealSheafData) (V : Y.Opens) (V' : P.Opens) (hVV : ι ''ᵁ V' = V)
    (e : V' ≤ ι ⁻¹ᵁ V) (s : Γ(Y, V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap ι) V' (ι.appLE V V' e s) = ι ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s := by
  apply le_antisymm
  · intro x hx
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨W', hW', hid, hxW⟩ := hx
    have h1 : ι ''ᵁ W'.1 ≤ V := hVV ▸ ι.image_mono hW'
    show ι.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup]
    refine ⟨⟨ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion ι⟩, h1, ?_, ⟨x, hxW, rfl⟩⟩
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.map_homOfLE_appLE] at hid
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.eq_span_of_comap_eq_span ι hid, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_inv_appLE ι V W'.1 _ h1]
  · intro x hx
    have hx' : ι.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s := hx
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup] at hx'
    obtain ⟨W, hWV, hid, hxW⟩ := hx'
    have hWr : W.1 ≤ ι.opensRange := hWV.trans (hVV ▸ ι.image_le_opensRange V')
    let W' : P.affineOpens := ⟨ι ⁻¹ᵁ W.1, W.2.preimage_of_isOpenImmersion ι hWr⟩
    have hW'V' : W'.1 ≤ V' := (ι.preimage_mono hWV).trans (by rw [← hVV, ι.preimage_image_eq])
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup]
    refine ⟨W', hW'V', ?_, hxW⟩
    have hW1 : (⟨ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion ι⟩ : Y.affineOpens) ≤ W :=
      ι.image_preimage_le W.1
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.map_homOfLE_appLE, ← I.map_ideal hW1, hid,
      Ideal.map_span, Set.image_singleton, ← CommRingCat.comp_apply, ← Functor.map_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.comap_span_singleton_appIso]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appIso_hom_map_homOfLE ι V W'.1 _ _ s

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ample_pullback_to_affine : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AmpleOverPullsBackToAffine.{u} := by
  intro X Y φ L U hU hA w
  have hrange : (pullback.fst φ hU.fromSpec) ''ᵁ ⊤ = φ ⁻¹ᵁ U := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]
  have hw : (pullback.fst φ hU.fromSpec).base w ∈ φ ⁻¹ᵁ U := by
    rw [← hrange]; exact ⟨w, trivial, rfl⟩
  obtain ⟨n, hn, s, hs, hy, hle, haff⟩ := hA.2.2 ⟨U, hU⟩ (φ ⁻¹ᵁ U) _ hw le_rfl
  have e : (⊤ : (pullback φ hU.fromSpec : Scheme.{u}).Opens) ≤
      (pullback.fst φ hU.fromSpec) ⁻¹ᵁ (φ ⁻¹ᵁ U) := by
    rw [← hrange, Scheme.Hom.preimage_image_eq]
  refine ⟨n, hn, (pullback.fst φ hU.fromSpec).appLE (φ ⁻¹ᵁ U) ⊤ e s, ?_, ?_, ?_⟩
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.comap_pow_of_isOpenImmersion]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.appLE_mem_idealSections_comap _ _ _ _ e s hs
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.comap_pow_of_isOpenImmersion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.nonvanishingLocus_comap _ _ _ _ hrange e s]
    exact hy
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.comap_pow_of_isOpenImmersion, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.nonvanishingLocus_comap _ _ _ _ hrange e s]
    refine haff.preimage_of_isOpenImmersion _ (hle.trans ?_)
    rw [← hrange, Scheme.Hom.image_top_eq_opensRange]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.PullbackToAffine
