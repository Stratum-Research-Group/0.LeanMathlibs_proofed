import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Limits
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

theorem isSchemeTheoreticallyDominant_toImage {Z Y : Scheme.{u}} (f : Z ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Y.affineOpens)
    (fun U ↦ ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · simp only [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

theorem ker_pullbackSnd_comp_of_dominant {Z W Y Y' : Scheme.{u}} (a : Z ⟶ W) (ι : W ⟶ Y) (g : Y' ⟶ Y)
    [Flat g] [IsSchemeTheoreticallyDominant a] [QuasiCompact a] :
    Scheme.Hom.ker (pullback.snd (a ≫ ι) g) = Scheme.Hom.ker (pullback.snd ι g) := by
  have h : pullback.snd (a ≫ ι) g = (pullbackRightPullbackFstIso ι g a).inv ≫
      pullback.snd a (pullback.fst ι g) ≫ pullback.snd ι g := by
    rw [← pullbackRightPullbackFstIso_hom_snd, Iso.inv_hom_id_assoc]
  rw [h, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp,
    (pullback.snd a (pullback.fst ι g)).ker_eq_bot, Scheme.IdealSheafData.map_bot]

theorem ker_comap_of_flat {Z Y Y' : Scheme.{u}} (f : Z ⟶ Y) [QuasiCompact f] (g : Y' ⟶ Y) [Flat g] :
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g) := by
  have := isSchemeTheoreticallyDominant_toImage f
  have h := ker_pullbackSnd_comp_of_dominant f.toImage f.imageι g
  rw [Scheme.Hom.toImage_imageι] at h
  rw [h, ← pullbackSymmetry_hom_comp_fst, Scheme.Hom.ker_comp_of_isIso]
  rfl

theorem ker_flat_base_change : Desingularization.FunctorialResolution.Ingredients.KernelFlatBaseChangeAffine.{u} := by
  intro Z Y Y' f _ g _
  exact ker_comap_of_flat f g

theorem ker_pullbackSnd_congr {W Y Y' : Scheme.{u}} {u v : W ⟶ Y} (g : Y' ⟶ Y) (e : u = v) :
    Scheme.Hom.ker (pullback.snd u g) = Scheme.Hom.ker (pullback.snd v g) := by
  subst e
  rfl

theorem comap_inf_of_flat : Desingularization.FunctorialResolution.Ingredients.IdealSheafInfComapFlat.{u} := by
  intro Y Y' g _ I I'
  let Is : Bool → Y.IdealSheafData := fun b => cond b I I'
  let X : Bool → Scheme.{u} := fun b => (Is b).subscheme
  let f : (b : Bool) → X b ⟶ Y := fun b => (Is b).subschemeι
  let h : (∐ X) ⟶ Y := Sigma.desc f
  haveI : QuasiCompact h := by
    constructor
    intro U hU hc
    have e : (h : (∐ X : Scheme.{u}) → Y) ⁻¹' U =
        ⋃ b, (Sigma.ι X b : X b → (∐ X : Scheme.{u})) '' ((f b : X b → Y) ⁻¹' U) := by
      ext x
      obtain ⟨y, hy⟩ := (sigmaOpenCover X).covers x
      obtain ⟨b, z, rfl⟩ : ∃ (b : Bool) (z : X b), Sigma.ι X b z = x := ⟨_, y, hy⟩
      clear y hy
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      have key : ∀ (c : Bool) (z : X c), h (Sigma.ι X c z) = f c z := fun c z => by
        rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
      constructor
      · intro hx
        exact ⟨b, z, by rwa [← key], rfl⟩
      · rintro ⟨b', y', hy', hxy⟩
        rw [← hxy, key]
        exact hy'
    rw [e]
    exact isCompact_iUnion fun b =>
      (QuasiCompact.isCompact_preimage (f := f b) U hU hc).image (Sigma.ι X b).continuous
  refine le_antisymm (le_inf (Scheme.IdealSheafData.comap_mono g inf_le_left)
    (Scheme.IdealSheafData.comap_mono g inf_le_right)) ?_
  have hker : h.ker ≤ I ⊓ I' := by
    refine le_inf ?_ ?_
    · have := Scheme.Hom.le_ker_comp (Sigma.ι X true) h
      simpa [h, f, Is] using this
    · have := Scheme.Hom.le_ker_comp (Sigma.ι X false) h
      simpa [h, f, Is] using this
  have hc := Scheme.IdealSheafData.comap_mono g hker
  dsimp only at hc
  refine le_trans ?_ hc
  rw [ker_comap_of_flat h g]
  let E := Sigma.desc (fun b => pullback.fst (pullback.fst h g) (Sigma.ι X b))
  haveI : IsIso E := by
    apply FinitaryPreExtensive.isIso_sigmaDesc_fst
    have : Sigma.desc (Sigma.ι X) = 𝟙 _ := by ext; simp
    rw [this]; infer_instance
  rw [← Scheme.Hom.ker_comp_of_isIso E]
  let k := fun b => pullback.fst (pullback.fst h g) (Sigma.ι X b) ≫ pullback.snd h g
  have hE : E ≫ pullback.snd h g = Sigma.desc k := by ext b; simp [E, k]
  rw [hE]
  have hk : ∀ b, (Is b).comap g ≤ (k b).ker := by
    intro b
    have hb : (Is b).comap g = (f b).ker.comap g := by simp [f]
    rw [hb, ker_comap_of_flat (f b) g]
    have : k b = pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd h g)
        (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, Sigma.ι_desc]) ≫
        pullback.snd (f b) g := by rw [pullback.lift_snd]
    rw [this]
    exact Scheme.Hom.le_ker_comp _ _
  set J := I.comap g ⊓ I'.comap g with hJdef
  have hJ : ∀ b, J ≤ (k b).ker := by
    intro b
    cases b
    · exact inf_le_right.trans (hk false)
    · exact inf_le_left.trans (hk true)
  have fac : Sigma.desc k = Sigma.desc (fun b => (k b).toImage ≫
      Scheme.IdealSheafData.inclusion (hJ b)) ≫ J.subschemeι := by
    ext b; simp
  rw [fac]
  calc J = J.subschemeι.ker := J.ker_subschemeι.symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

end Desingularization.FunctorialResolution
