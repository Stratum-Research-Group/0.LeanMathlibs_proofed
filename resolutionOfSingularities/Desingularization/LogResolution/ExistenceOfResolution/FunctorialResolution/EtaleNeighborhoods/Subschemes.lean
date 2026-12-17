import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (m : X ⟶ Y) (K : X.IdealSheafData)
    (hK : K = I.comap m) : ∃ k : K.subscheme ⟶ I.subscheme, k ≫ I.subschemeι = K.subschemeι ≫ m ∧
      (IsOpenImmersion m → IsOpenImmersion k) ∧ (Etale m → Etale k) ∧
      Set.range k = I.subschemeι ⁻¹' Set.range m := by
  subst hK
  refine ⟨(I.comapIso m).hom ≫ pullback.snd _ _, ?_, fun _ => inferInstance, fun _ => inferInstance, ?_⟩
  · rw [Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (I.comapIso m).hom.surjective, Set.image_univ, Scheme.Pullback.range_snd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_le_etale_inclusion_of_etale {W X : Scheme.{u}} (be : W ⟶ X) [Etale be] (K : X.IdealSheafData)
    (L : W.IdealSheafData) (h : L.subscheme ⟶ K.subscheme) [Etale h]
    (hh : h ≫ K.subschemeι = L.subschemeι ≫ be) :
    ∃ hle : K.comap be ≤ L, Etale (Scheme.IdealSheafData.inclusion hle) := by
  have hle : K.comap be ≤ L := by
    calc K.comap be = (pullback.fst be K.subschemeι).ker := rfl
      _ ≤ (pullback.lift L.subschemeι h hh.symm ≫ pullback.fst be K.subschemeι).ker :=
          Scheme.Hom.le_ker_comp _ _
      _ = L := by rw [pullback.lift_fst, Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨hle, ?_⟩
  obtain ⟨q, hq, -, hqe, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap K be _ rfl
  have : Etale q := hqe inferInstance
  have hiq : Scheme.IdealSheafData.inclusion hle ≫ q = h := by
    rw [← cancel_mono K.subschemeι, Category.assoc, hq,
      Scheme.IdealSheafData.inclusion_subschemeι_assoc, hh]
  have : Etale (Scheme.IdealSheafData.inclusion hle ≫ q) := hiq ▸ inferInstance
  exact Etale.of_comp _ q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.eq_of_le_of_etale_inclusion {W : Scheme.{u}} {M L : W.IdealSheafData} (hle : M ≤ L)
    (hi : Etale (Scheme.IdealSheafData.inclusion hle)) (hs : (M.support : Set W) ⊆ L.support) : M = L := by
  obtain ⟨i, hi_def⟩ : ∃ i, i = Scheme.IdealSheafData.inclusion hle := ⟨_, rfl⟩
  have hfac : i ≫ M.subschemeι = L.subschemeι := by
    rw [hi_def]; exact Scheme.IdealSheafData.inclusion_subschemeι hle
  have : Etale i := hi_def ▸ hi
  have : Mono i := mono_of_mono_fac hfac
  have : IsClosedImmersion (i ≫ M.subschemeι) := by rw [hfac]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp_isClosedImmersion i M.subschemeι
  have : Surjective i := by
    constructor
    intro m
    have h1 : M.subschemeι m ∈ (L.support : Set W) := by
      apply hs
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨m, rfl⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at h1
    obtain ⟨l, hl⟩ := h1
    refine ⟨l, M.subschemeι.isEmbedding.injective ?_⟩
    rw [← hl, ← hfac]
    rfl
  have : IsIso i := Flat.isIso_of_surjective_of_mono i
  calc M = M.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι M).symm
    _ = (i ≫ M.subschemeι).ker := (Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = L := by rw [hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_comap_eq_of_etale_section {W X : Scheme.{u}} (al be : W ⟶ X) [Etale be] (K : X.IdealSheafData)
    (h : (K.comap al).subscheme ⟶ K.subscheme) [Etale h]
    (hh : h ≫ K.subschemeι = (K.comap al).subschemeι ≫ be) (w : (K.comap al).subscheme) :
    ∃ O : W.Opens, (K.comap al).subschemeι w ∈ O ∧ IsAffineOpen O ∧
      K.comap (O.ι ≫ al) = K.comap (O.ι ≫ be) := by
  obtain ⟨hle, hi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_le_etale_inclusion_of_etale be K (K.comap al) h hh
  obtain ⟨i, hi_def⟩ : ∃ i, i = Scheme.IdealSheafData.inclusion hle := ⟨_, rfl⟩
  have hfac : i ≫ (K.comap be).subschemeι = (K.comap al).subschemeι := by
    rw [hi_def]; exact Scheme.IdealSheafData.inclusion_subschemeι hle
  have : Etale i := hi_def ▸ hi
  have : Mono i := mono_of_mono_fac hfac
  have : IsOpenImmersion i := IsOpenImmersion.of_flat_of_mono i
  obtain ⟨C, hC⟩ : ∃ C : Set W, C = (K.comap be).subschemeι '' (Set.range i)ᶜ := ⟨_, rfl⟩
  have hCc : IsClosed C := hC ▸
    (K.comap be).subschemeι.isClosedEmbedding.isClosedMap _ i.isOpenEmbedding.isOpen_range.isClosed_compl
  have hwC : (K.comap al).subschemeι w ∈ Cᶜ := by
    rw [hC]
    rintro ⟨m, hm, hmw⟩
    apply hm
    refine ⟨w, (K.comap be).subschemeι.isEmbedding.injective ?_⟩
    rw [hmw, ← hfac]
    rfl
  obtain ⟨_, ⟨O, hO, rfl⟩, hwO, hOC⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hwC hCc.isOpen_compl
  refine ⟨O, hwO, hO, ?_⟩
  have hL' : K.comap ((Scheme.Opens.ι O) ≫ al) = (K.comap al).comap (Scheme.Opens.ι O) :=
    Scheme.IdealSheafData.comap_comp _ _ _
  obtain ⟨kO, hkO, hkOo, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap (K.comap al) (Scheme.Opens.ι O) (K.comap ((Scheme.Opens.ι O) ≫ al)) hL'
  have : IsOpenImmersion kO := hkOo inferInstance
  have hh' : (kO ≫ h) ≫ K.subschemeι =
      (K.comap ((Scheme.Opens.ι O) ≫ al)).subschemeι ≫ ((Scheme.Opens.ι O) ≫ be) := by
    rw [Category.assoc, hh, ← Category.assoc, hkO, Category.assoc]
  obtain ⟨hle', hi'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_le_etale_inclusion_of_etale ((Scheme.Opens.ι O) ≫ be) K (K.comap ((Scheme.Opens.ι O) ≫ al)) (kO ≫ h) hh'
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.eq_of_le_of_etale_inclusion hle' hi' ?_).symm
  intro x hx
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hx ⊢
  have hx' : (Scheme.Opens.ι O) x ∈ ((K.comap be).support : Set W) := by
    rw [Scheme.IdealSheafData.support_comap]; exact hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx'
  obtain ⟨m, hm⟩ := hx'
  by_cases hmi : m ∈ Set.range i
  · obtain ⟨l, rfl⟩ := hmi
    have : (Scheme.Opens.ι O) x ∈ ((K.comap al).support : Set W) := by
      rw [← Scheme.IdealSheafData.range_subschemeι, ← hm]
      exact ⟨l, by rw [← hfac]; rfl⟩
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  · have hxO : (Scheme.Opens.ι O) x ∈ (O : Set W) := x.2
    exact absurd (hC ▸ ⟨m, hmi, hm⟩ : (Scheme.Opens.ι O) x ∈ C) (hOC hxO)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
