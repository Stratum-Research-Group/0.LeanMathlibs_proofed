import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafData
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Desingularization.Blowup
namespace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

theorem map_mem_nonZeroDivisors_of_flat {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    {a : R} (ha : a ∈ nonZeroDivisors R) : φ a ∈ nonZeroDivisors S := by
  let _ := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h1 : IsSMulRegular R a := by
    intro x y hxy
    have := (isRegular_iff_mem_nonZeroDivisors.mpr ha).1
    simpa [smul_eq_mul] using this hxy
  have h2 : IsSMulRegular S (φ a) := h1.of_flat
  rw [← isRegular_iff_mem_nonZeroDivisors]
  refine ⟨fun x y hxy => h2 (by simpa [smul_eq_mul] using hxy), fun x y hxy => h2 ?_⟩
  simpa [smul_eq_mul, mul_comm] using hxy

theorem isLocallyGeneratedByNonZeroDivisor_comap_of_flat {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (f : X ⟶ Y) [Flat f] : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap f) := by
  intro x
  obtain ⟨U, a, hxU, ha, hIspan⟩ := hI (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) (u := f ⁻¹ᵁ U.1) hxU (f ⁻¹ᵁ U.1).2
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ U.1 := hVU
  refine ⟨⟨V, hV⟩, (f.appLE U.1 V e).hom a, hxV, ?_, ?_⟩
  · exact map_mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e) ha
  · rw [Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ e {a} hIspan,
      Set.image_singleton]

theorem isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat {X X' Y : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (g : Y ⟶ X) [Flat g] :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π g) (I.comap g) := by
  refine ⟨?_, fun W k hk => ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, ← pullback.condition,
      Scheme.IdealSheafData.comap_comp]
    exact isLocallyGeneratedByNonZeroDivisor_comap_of_flat h.1 _
  · rw [← Scheme.IdealSheafData.comap_comp] at hk
    obtain ⟨a, ha, hau⟩ := h.2 W (k ≫ g) hk
    refine ⟨pullback.lift a k ha, pullback.lift_snd _ _ _, fun b hb => ?_⟩
    have hb1 : (b ≫ pullback.fst π g) ≫ π = k ≫ g := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hau _ hb1
    · rw [pullback.lift_snd]; exact hb

theorem ker_toImage_eq_bot {Z X : Scheme.{u}} (f : Z ⟶ X) [QuasiCompact f] :
    f.toImage.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : X.affineOpens => (⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩ : f.image.affineOpens))
    ?_ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

theorem comap_ker_eq_ker_pullback_snd_of_flat {Z X Y : Scheme.{u}} (h : Z ⟶ X) [QuasiCompact h] (g : Y ⟶ X)
    [Flat g] : h.ker.comap g = (pullback.snd h g).ker := by
  let m : pullback h g ⟶ pullback g h.ker.subschemeι :=
    pullback.lift (pullback.snd h g) (pullback.fst h g ≫ h.toImage) (by
      rw [← pullback.condition]; exact (by simp [Category.assoc] : _ = _).symm)
  have hm : m ≫ pullback.fst g h.ker.subschemeι = pullback.snd h g := pullback.lift_fst _ _ _
  have big : IsPullback (m ≫ pullback.fst g h.ker.subschemeι) (pullback.fst h g) g
      (h.toImage ≫ h.imageι) := by
    rw [hm, h.toImage_imageι]; exact (IsPullback.of_hasPullback h g).flip
  have sq : IsPullback m (pullback.fst h g) (pullback.snd g h.ker.subschemeι) h.toImage :=
    IsPullback.of_right big (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have : IsSchemeTheoreticallyDominant h.toImage := ⟨ker_toImage_eq_bot h⟩
  have hd : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback sq.flip
  rw [← hm, Scheme.Hom.ker_comp, m.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  rfl

theorem comap_map_eq_of_flat_of_mono {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Mono g]
    [QuasiCompact g] (J : Y.IdealSheafData) : (J.map g).comap g = J := by
  rw [Scheme.IdealSheafData.map, comap_ker_eq_ker_pullback_snd_of_flat]
  have hsnd : pullback.snd (J.subschemeι ≫ g) g = pullback.fst _ _ ≫ J.subschemeι := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition]
  have : IsIso (pullback.fst (J.subschemeι ≫ g) g) := by
    refine ⟨⟨pullback.lift (𝟙 _) J.subschemeι (by simp), ?_, pullback.lift_fst _ _ _⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hsnd]
  rw [hsnd, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem isBlowupAlongIdealSheaf_pullback_snd_of_map {X X' Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Mono g]
    [QuasiCompact g] (J : Y.IdealSheafData) {π : X' ⟶ X} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π (J.map g)) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π g) J := by
  simpa [comap_map_eq_of_flat_of_mono] using isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat h g

end Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange
