import Mathlib
import Foliation.Compat.Blowups.BlowupBasic
import Foliation.Compat.Blowups.BlowupCoproduct
import Foliation.Compat.Blowups.BlowupOpenCover
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Blowup.StrictTransform
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Descent.AffineRule
import ResolutionCharZero.ForMathlib.ClopenSubscheme
import Foliation.Compat.Blowups.SchemeCoproduct
import ResolutionCharZero.ForMathlib.ReducedImage
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Resolution.Extract
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem noetherianSpace_of_isClosedImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem noetherianSpace_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem range_comp_base {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem quasiCompact_strictTransformMorphism_of_noetherianSpace {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (strictTransformMorphism π Z D) := by
  have := noetherianSpace_of_isOpenImmersion (Scheme.Opens.ι (strictTransformOpenPart π Z D))
    (noetherianSpace_of_isClosedImmersion (D.comap π).subschemeι h)
  infer_instance

private theorem ker_eq_of_iso_comp {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact ker_eq_of_isIso_factor f g e.hom h

private theorem ker_comap_ι_of_preimage_subset {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have hcoePre : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have hrangeV : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [range_comp_base, Scheme.Opens.range_ι, Scheme.Opens.range_ι, hcoePre,
      Set.image_preimage_eq_inter_range, hrangeV, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [ker_comap_ι_eq_ker_morphismRestrict (Scheme.Opens.ι V ≫ a) U,
    ker_comap_ι_eq_ker_morphismRestrict a U]
  exact ker_eq_of_iso_comp _ _ _ hcomm

private theorem exists_iso_subscheme_congr {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem image_mem_irreducibleComponents {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (hcl : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have hTirr : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD hsubD
    have hDr : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, hzD, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := hTirr.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, hsubD ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range hcl.isOpen_compl hw ⟨z, hzD, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := hDr hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ hO₁ hO₂ h₁ h₂
        obtain ⟨x₁, hx₁D, hx₁O⟩ := h₁
        obtain ⟨x₂, hx₂D, hx₂O⟩ := h₂
        obtain ⟨y, hyD, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ hO₁) (hf.isOpenMap _ hO₂)
            ⟨f x₁, hx₁D, ⟨x₁, hx₁O, rfl⟩⟩ ⟨f x₂, hx₂D, ⟨x₂, hx₂O, rfl⟩⟩
        obtain ⟨a₁, ha₁, ha₁e⟩ := hy1
        obtain ⟨a₂, ha₂, ha₂e⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [ha₂e]
          exact hyD
        · have hEq : a₂ = a₁ := hf.injective (ha₂e.trans ha₁e.symm)
          rw [hEq]
          exact ha₁
    have hTle : T ≤ f ⁻¹' D := fun x hx => hsubD ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := hDr hy
    exact ⟨a, hT.2 hpre hTle hy, rfl⟩
  exact ⟨hTirr.image f hf.continuous.continuousOn, hmax⟩

private def coprodReassocHom (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def coprodReassocInv (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem isIso_coprodReassocHom (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (coprodReassocHom A F G) := by
  refine ⟨⟨coprodReassocInv A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodReassocHom, coprodReassocInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [coprodReassocHom, coprodReassocInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem isBlowup_coprod_total {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.desc a g) K) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have hmap : Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.coprod ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact Desingularization.Blowup.isBlowupAlongIdealSheaf_id_top _
  have := isIso_coprodReassocHom A F G
  have hfac : coprodReassocHom A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodReassocHom, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact isBlowup_of_isIso_factor _ _ (coprodReassocHom A F G) hfac _ hmap

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : ExtractSetup k Y pY)

theorem aliveIdeal_succ_eq (i : ℕ) :
    S.aliveIdeal (i + 1) =
      Desingularization.Blowup.strictTransform (S.blowdown i) (S.ambientCenter i) (S.aliveIdeal i) :=
  S.aliveIdeal_succ i

theorem aliveι_def (j : ℕ) : S.aliveι j = (S.aliveIdeal j).subschemeι := rfl

theorem noetherianSpace_aliveScheme (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.level j)) :
    TopologicalSpace.NoetherianSpace ↥(S.aliveScheme j) :=
  noetherianSpace_of_isClosedImmersion (S.aliveι j) h

def frozenOpen (i : ℕ) (h : _root_.IsOpen (S.frozenLocus i)) : (S.aliveScheme i).Opens :=
  ⟨S.frozenLocus i, h⟩

theorem frozenOpen_coe (i : ℕ) (h : _root_.IsOpen (S.frozenLocus i)) :
    ((S.frozenOpen i h : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) =
      S.frozenLocus i := rfl

theorem mem_frozenOpen (i : ℕ) (h : _root_.IsOpen (S.frozenLocus i)) (x : ↥(S.aliveScheme i)) :
    x ∈ S.frozenOpen i h ↔ x ∈ S.frozenLocus i := Iff.rfl

theorem image_frozenLocus_subset_support (i : ℕ) :
    ⇑(S.aliveι i).base '' (S.frozenLocus i) ⊆
      ((S.ambientCenter i).support : Set ↥(S.level i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.mem_frozenComponents i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem range_aliveMap_subset_frozenCompl (i : ℕ) (_hi : i < S.len)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.level (i + 1)))
    (hopen : _root_.IsOpen (S.frozenLocus i)) :
    Set.range ⇑(S.aliveMap i).base ⊆
      ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (strictTransformMorphism (S.blowdown i) (S.ambientCenter i) (S.aliveIdeal i)) :=
    quasiCompact_strictTransformMorphism_of_noetherianSpace _ _ _ hN'
  have hιemb : Topology.IsClosedEmbedding ⇑(S.aliveι i).base :=
    Scheme.Hom.isClosedEmbedding (S.aliveι i)
  have hUcoe : ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))
      = (S.frozenLocus i)ᶜ := by
    rw [S.frozenCompl_coe i, S.frozenClosed_coe i]
  have hRclosed : IsClosed (⇑(S.aliveι i).base ''
      ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))) := by
    refine hιemb.isClosedMap _ ?_
    rw [hUcoe]
    exact hopen.isClosed_compl
  have hsub : (((S.aliveIdeal i).support : Set ↥(S.level i)) \
        ((S.ambientCenter i).support : Set ↥(S.level i)))
      ⊆ ⇑(S.aliveι i).base ''
        ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
    rintro w ⟨hw, hw'⟩
    have hw2 : w ∈ Set.range ⇑(S.aliveι i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.aliveIdeal i)]
      exact hw
    obtain ⟨z, rfl⟩ := hw2
    refine ⟨z, ?_, rfl⟩
    rw [hUcoe]
    intro hz
    exact hw' (S.image_frozenLocus_subset_support i ⟨z, hz, rfl⟩)
  have hcl : closure (⇑(S.blowdown i).base ⁻¹'
        (((S.aliveIdeal i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i))))
      ⊆ ⇑(S.blowdown i).base ⁻¹' (⇑(S.aliveι i).base ''
        ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (hRclosed.preimage (S.blowdown i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.aliveι (i + 1)).base x ∈
      ((S.aliveIdeal (i + 1)).support : Set ↥(S.level (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.aliveIdeal (i + 1))]
    exact Set.mem_range_self x
  rw [S.aliveIdeal_succ i, support_strictTransform] at h1
  have h2 := hcl h1
  have he : ⇑(S.aliveι i).base (⇑(S.aliveMap i).base x)
      = ⇑(S.blowdown i).base (⇑(S.aliveι (i + 1)).base x) := by
    have h := congrArg (fun m : S.aliveScheme (i + 1) ⟶ S.level i => ⇑m.base x) (S.aliveMap_comp i)
    simpa using h
  have h3 : ⇑(S.aliveι i).base (⇑(S.aliveMap i).base x) ∈
      ⇑(S.aliveι i).base ''
        ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have hzz : z = ⇑(S.aliveMap i).base x := hιemb.injective hzeq
  rw [← hzz]
  exact hz

theorem exists_iso_frozenScheme_frozenOpen (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.aliveScheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i))
    (hopen : _root_.IsOpen (S.frozenLocus i)) :
    ∃ e : S.frozenScheme i ≅ Scheme.Opens.toScheme (S.frozenOpen i hopen),
      e.hom ≫ Scheme.Opens.ι (S.frozenOpen i hopen) = S.frozenι i := by
  have := hN
  have hC : IsClosed ((S.frozenOpen i hopen : (S.aliveScheme i).Opens) :
      Set ↥(S.aliveScheme i)) := S.isClosed_frozenLocus i
  have hIeq : S.frozenIdeal i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.frozenOpen i hopen : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.aliveScheme i)) := by
    rw [S.frozenIdeal_eq i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.frozenClosed_coe i)
  exact exists_iso_subscheme_congr hIeq _
    (exists_iso_subscheme_vanishingIdeal_of_isClosed (S.frozenOpen i hopen) hC)

private theorem isBlowup_aliveStep (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.aliveScheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i))
    (hopen : _root_.IsOpen (S.frozenLocus i))
    (hf : Set.range ⇑(S.aliveMap i).base ⊆ Set.range ⇑(S.frozenCompl i).ι.base)
    (hkey : Desingularization.Blowup.IsBlowupAlongIdealSheaf (IsOpenImmersion.lift (S.frozenCompl i).ι (S.aliveMap i) hf)
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι)) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.desc (S.aliveMap i) (S.frozenι i)) (S.aliveCenter i) := by
  have := hN
  have hUcoe : ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))
      = (S.frozenLocus i)ᶜ := by
    rw [S.frozenCompl_coe i, S.frozenClosed_coe i]
  have hVcoe : ((S.frozenOpen i hopen : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))
      = S.frozenLocus i := rfl
  have hcompl : IsCompl (S.frozenCompl i) (S.frozenOpen i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, hUcoe, hVcoe, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, hUcoe, hVcoe, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', he'⟩ := S.exists_iso_frozenScheme_frozenOpen i hN hopen
  have hg : Set.range ⇑(S.frozenι i).base ⊆ Set.range ⇑(S.frozenOpen i hopen).ι.base := by
    rw [← he']
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have hliftV : IsOpenImmersion.lift (S.frozenOpen i hopen).ι (S.frozenι i) hg = e'.hom := by
    refine (cancel_mono (S.frozenOpen i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, he']
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.frozenOpen i hopen).ι (S.frozenι i) hg) := by
    rw [hliftV]
    infer_instance
  have hNU : TopologicalSpace.NoetherianSpace ↥((S.frozenCompl i).toScheme) :=
    noetherianSpace_of_isOpenImmersion (S.frozenCompl i).ι hN
  have hNsub : TopologicalSpace.NoetherianSpace
      ↥(((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subscheme) :=
    noetherianSpace_of_isClosedImmersion
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι hNU
  have hq1 : AlgebraicGeometry.QuasiCompact
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι := inferInstance
  have hq2 : AlgebraicGeometry.QuasiCompact
      (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
        (S.frozenCompl i).ι) := inferInstance
  have hJU : (S.aliveCenter i).comap (S.frozenCompl i).ι
      = (S.ambientCenterTrace i).comap (S.frozenCompl i).ι := by
    rw [S.aliveCenter_eq i]
    exact comap_ker_subschemeι_comp _ _
  have hJV : (S.aliveCenter i).comap (S.frozenOpen i hopen).ι = ⊤ := by
    rw [S.aliveCenter_eq i]
    refine Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ ?_
    intro x hx
    have hx' : ⇑(S.frozenOpen i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
          (S.frozenCompl i).ι)).support : Set ↥(S.aliveScheme i)) := hx
    rw [Scheme.Hom.support_ker (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
      (S.frozenCompl i).ι)] at hx'
    have hsubU : Set.range ⇑((((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
        (S.frozenCompl i).ι)).base
        ⊆ ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
      rw [← Scheme.Opens.range_ι (S.frozenCompl i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι).base z, by simp⟩
    have hclosedU : IsClosed
        ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
      rw [hUcoe]
      exact hopen.isClosed_compl
    have hmem := closure_minimal hsubU hclosedU hx'
    rw [hUcoe] at hmem
    refine hmem ?_
    have h0 : ⇑(S.frozenOpen i hopen).ι.base x ∈
        Set.range ⇑(S.frozenOpen i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have hoi : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.frozenCompl i).toScheme (S.frozenOpen i hopen).toScheme) ⟶ S.aliveScheme i)
        (S.frozenOpen i hopen).ι (S.frozenCompl i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.frozenOpen i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.frozenCompl i).ι)
  refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover _ _
    (fun b : Bool => cond b (S.frozenCompl i).toScheme (S.frozenOpen i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.frozenCompl i).toScheme (S.frozenOpen i hopen).toScheme) ⟶ S.aliveScheme i)
      (S.frozenOpen i hopen).ι (S.frozenCompl i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.frozenLocus i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.frozenOpen i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.frozenCompl i).ι.base
      rw [Scheme.Opens.range_ι, hUcoe]
      exact hx
  · intro b
    cases b
    · show Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc (S.aliveMap i) (S.frozenι i))
        (S.frozenOpen i hopen).ι) ((S.aliveCenter i).comap (S.frozenOpen i hopen).ι)
      rw [hJV]
      obtain ⟨e, he1, _⟩ :=
        Desingularization.Blowup.exists_iso_pullback_coprod_desc_right (S.aliveMap i) (S.frozenι i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.aliveMap i) (S.frozenι i))
          (S.frozenOpen i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_isIso _
    · show Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd (coprod.desc (S.aliveMap i) (S.frozenι i))
        (S.frozenCompl i).ι) ((S.aliveCenter i).comap (S.frozenCompl i).ι)
      rw [hJU]
      obtain ⟨e, he1, _⟩ :=
        Desingularization.Blowup.exists_iso_pullback_coprod_desc_left (S.aliveMap i) (S.frozenι i) hcompl hf hg
      exact isBlowup_of_isIso_factor _ _ e.hom he1 _ hkey

theorem isReduced_aliveScheme [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.len → AlgebraicGeometry.IsNoetherian (S.level j))
    (j : ℕ) (hj : j ≤ S.len) :
    AlgebraicGeometry.IsReduced (S.aliveScheme j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.emb_closedImmersion
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) := inferInstance
    exact isReduced_subscheme_ker (S.emb ≫ S.ambientSeq.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.len := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.aliveIdeal n).subscheme := ih (le_of_lt hn)
    have hNoeth : TopologicalSpace.NoetherianSpace ↥(S.level (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.level (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (strictTransformMorphism (S.blowdown n) (S.ambientCenter n) (S.aliveIdeal n)) :=
      quasiCompact_strictTransformMorphism_of_noetherianSpace _ _ _ hNoeth
    exact isReduced_subscheme_strictTransform (S.blowdown n) (S.ambientCenter n)
      (S.aliveIdeal n) (S.ambientSeq.isBlowup_blowupMap n hn)

theorem isBlowup_transition_of_isBlowup_aliveStep (i : ℕ)
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.desc (S.aliveMap i) (S.frozenι i)) (S.aliveCenter i)) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (S.transition i) (S.totalCenter i) := by
  have hq1 : AlgebraicGeometry.QuasiCompact (S.aliveCenter i).subschemeι := inferInstance
  have hq2 : AlgebraicGeometry.QuasiCompact ((S.aliveCenter i).subschemeι ≫
      (coprod.inl : S.aliveScheme i ⟶ S.totalSpace i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.aliveScheme i ⟶ S.totalSpace i) := Desingularization.Blowup.instQuasiCompactCoprodInl _ _
    infer_instance
  have hinl : (S.totalCenter i).comap (coprod.inl : S.aliveScheme i ⟶ S.totalSpace i)
      = S.aliveCenter i := by
    rw [S.totalCenter_eq i, Desingularization.Blowup.ker_comp_coprod_inl_comap_inl,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.totalCenter i).comap (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) = ⊤ := by
    rw [S.totalCenter_eq i]
    exact Desingularization.Blowup.ker_comp_coprod_inl_comap_inr _
  exact isBlowup_coprod_total (S.aliveMap i) (S.frozenι i) (S.aliveCenter i) (S.totalCenter i)
    hinl hinr h

private theorem isBlowup_restricted_aliveStep (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (i : ℕ)
    (hi : i < S.len) (hNlev : AlgebraicGeometry.IsNoetherian (S.level i))
    (hNA : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i))
    (hopen : _root_.IsOpen (S.frozenLocus i))
    (hf : Set.range ⇑(S.aliveMap i).base ⊆ Set.range ⇑(S.frozenCompl i).ι.base) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (IsOpenImmersion.lift (S.frozenCompl i).ι (S.aliveMap i) hf)
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι) := by
  have := hNlev
  have := hNA
  have hUcoe : ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))
      = (S.frozenLocus i)ᶜ := by
    rw [S.frozenCompl_coe i, S.frozenClosed_coe i]
  have hUclosed : IsClosed ((S.frozenCompl i : (S.aliveScheme i).Opens) :
      Set ↥(S.aliveScheme i)) := by
    rw [hUcoe]
    exact hopen.isClosed_compl
  have hrangeU : Set.range ⇑(S.frozenCompl i).ι.base
      = ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) :=
    Scheme.Opens.range_ι _
  have hclos : AlgebraicGeometry.IsClosedImmersion ((S.frozenCompl i).ι ≫ S.aliveι i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have hcl2 : IsClosed (⇑(S.aliveι i).base ''
        ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))) :=
      (Scheme.Hom.isClosedEmbedding (S.aliveι i)).isClosedMap _ hUclosed
    have hr : Set.range ⇑((S.frozenCompl i).ι ≫ S.aliveι i).base
        = ⇑(S.aliveι i).base ''
          ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
      rw [range_comp_base, hrangeU]
    have hfin : IsClosed (Set.range ⇑((S.frozenCompl i).ι ≫ S.aliveι i).base) := by
      rw [hr]
      exact hcl2
    exact hfin
  have hIcomp : ∀ T ∈ irreducibleComponents ↥((S.frozenCompl i).toScheme),
      ¬ (⇑((S.frozenCompl i).ι ≫ S.aliveι i).base '' T
        ⊆ ((S.ambientCenter i).support : Set ↥(S.level i))) := by
    intro T hT hsub
    have hCmem : ⇑(S.frozenCompl i).ι.base '' T
        ∈ irreducibleComponents ↥(S.aliveScheme i) := by
      refine image_mem_irreducibleComponents _ (S.frozenCompl i).ι.isOpenEmbedding ?_ hT
      rw [hrangeU]
      exact hUclosed
    have himg : ⇑((S.frozenCompl i).ι ≫ S.aliveι i).base '' T
        = ⇑(S.aliveι i).base '' (⇑(S.frozenCompl i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [himg] at hsub
    have hfrozen : ⇑(S.frozenCompl i).ι.base '' T ∈ S.frozenComponents i := ⟨hCmem, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.frozenCompl i).ι.base t ∈ S.frozenLocus i :=
      Set.subset_sUnion_of_mem hfrozen ⟨t, ht, rfl⟩
    have h2 : ⇑(S.frozenCompl i).ι.base t
        ∈ ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
      rw [← hrangeU]
      exact Set.mem_range_self t
    rw [hUcoe] at h2
    exact h2 h1
  have hqι : AlgebraicGeometry.QuasiCompact (S.aliveι i) := inferInstance
  have hqj : AlgebraicGeometry.QuasiCompact ((S.frozenCompl i).ι ≫ S.aliveι i) := inferInstance
  have hOU : ((S.aliveι i ⁻¹ᵁ (S.ambientCenter i).support.compl :
        (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i))
      ⊆ ((S.frozenCompl i : (S.aliveScheme i).Opens) : Set ↥(S.aliveScheme i)) := by
    intro x hx
    have hx' : ⇑(S.aliveι i).base x
        ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := hx
    rw [hUcoe]
    intro hfr
    exact hx' (S.image_frozenLocus_subset_support i ⟨x, hfr, rfl⟩)
  have hkerV0 := ker_comap_ι_of_preimage_subset (S.aliveι i) (S.ambientCenter i).support.compl
    (S.frozenCompl i) hOU
  have hker_alive : Scheme.Hom.ker (S.aliveι i) = S.aliveIdeal i :=
    Scheme.IdealSheafData.ker_subschemeι (S.aliveIdeal i)
  have hST : Desingularization.Blowup.strictTransform (S.blowdown i) (S.ambientCenter i)
      (Scheme.Hom.ker ((S.frozenCompl i).ι ≫ S.aliveι i)) = S.aliveIdeal (i + 1) := by
    rw [S.aliveIdeal_succ i]
    refine strictTransform_congr_of_comap_eq (S.blowdown i) (S.ambientCenter i) _ _ ?_
    rw [hkerV0, hker_alive]
  have hstat := hres (S.level i) (S.level (i + 1)) ((S.frozenCompl i).toScheme)
      ((S.frozenCompl i).ι ≫ S.aliveι i) (S.blowdown i) (S.ambientCenter i)
      (S.ambientSeq.isBlowup_blowupMap i hi) hIcomp
  rw [show @Desingularization.Blowup.strictTransform = @Desingularization.Blowup.strictTransform from rfl, hST] at hstat
  obtain ⟨ψ, hψfac, hψbl⟩ := hstat
  have : Mono ((S.frozenCompl i).ι ≫ S.aliveι i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.frozenCompl i).ι (S.aliveMap i) hf := by
    refine (cancel_mono ((S.frozenCompl i).ι ≫ S.aliveι i)).mp ?_
    rw [hψfac, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.aliveMap_comp i).symm
  rw [hψ] at hψbl
  rw [Scheme.IdealSheafData.comap_comp] at hψbl
  exact hψbl

end ExtractSetup

def ExtractionIsolates (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len →
      _root_.IsOpen ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenLocus i)

def ExtractAmbientNoetherian (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len →
      AlgebraicGeometry.IsNoetherian ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)

theorem extractionWorks_of_extractionIsolates (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (hiso : ExtractionIsolates A hemb hsnc hsm)
    (hnoeth : ExtractAmbientNoetherian A hemb hsnc hsm)
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ExtractionWorks A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  set S := ExtractSetup.ofAffine A hemb hsnc hsm k Y pY with hSdef
  intro i hi
  have hopen : _root_.IsOpen (S.frozenLocus i) := hiso k Y pY i hi
  have hNlev : ∀ j, j ≤ S.len → TopologicalSpace.NoetherianSpace ↥(S.level j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.level j) := hnoeth k Y pY j hj
    infer_instance
  have hNA : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i) :=
    S.noetherianSpace_aliveScheme i (hNlev i (le_of_lt hi))
  have hRed : AlgebraicGeometry.IsReduced (S.aliveScheme i) :=
    S.isReduced_aliveScheme (fun j hj => hnoeth k Y pY j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.aliveMap i).base ⊆ Set.range ⇑(S.frozenCompl i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.range_aliveMap_subset_frozenCompl i hi hNA (hNlev (i + 1) hi) hopen
  have hkey := S.isBlowup_restricted_aliveStep hres i hi (hnoeth k Y pY i (le_of_lt hi))
    hNA hopen hf
  rw [S.totalTower_map_succ i]
  exact S.isBlowup_transition_of_isBlowup_aliveStep i
    (ExtractSetup.isBlowup_aliveStep S i hNA hopen hf hkey)

end Hironaka

end
