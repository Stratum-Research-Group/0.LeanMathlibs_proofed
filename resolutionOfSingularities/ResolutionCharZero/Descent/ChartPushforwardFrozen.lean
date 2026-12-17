import Mathlib
import Foliation.Compat.Blowups.BlowupExistence
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Descent.ChartCenterFlat
import ResolutionCharZero.Descent.ChartFrozenFlat
import ResolutionCharZero.Descent.ChartPushforward
import ResolutionCharZero.Descent.ComponentsVanishingFlat
import ResolutionCharZero.Descent.IdealSheafFlatDescent
import Foliation.Compat.Blowups.SchemeMorphismProperties
import ResolutionCharZero.Principalization.ClosedEmbedding.StrictTransformClosedImmersion
import ResolutionCharZero.Resolution.ChartExtract
import ResolutionCharZero.Resolution.Extract

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace ChartPushforward

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {S S' : ChartSetup k Y pY}

private theorem mem_irreducibleComponents_iff_image {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have hirrf : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have hirrg : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have himg : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro hC0
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := hC0
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨hirrf C hC.1, ?_⟩
    intro t ht hsub
    have hsub' : f '' C ⊆ t := hsub
    have hCt : C ⊆ g '' t := fun x hx => ⟨f x, hsub' ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (hirrg t ht) hCt
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro hC0
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := hC0
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := hirrg _ hC.1
      rwa [himg] at h1
    · intro t ht hsub
      have hsub' : C ⊆ t := hsub
      have himt : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hsub' hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (hirrf t ht) himt
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have hx'x : x' = x := hinj hxx
      rwa [← hx'x]

theorem mem_frozenComponents_iff (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len)
    (C : Set ↥(S.aliveScheme i)) :
    C ∈ S.frozenComponents i ↔
      ⇑((P.aliveIso i hi.le).hom) '' C ∈ S'.frozenComponents i := by
  have hgf : ∀ x : ↥(S.aliveScheme i),
      ((P.aliveIso i hi.le).inv).base (((P.aliveIso i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.aliveIso i hi.le) x
  have hfg : ∀ y : ↥(S'.aliveScheme i),
      ((P.aliveIso i hi.le).hom).base (((P.aliveIso i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.aliveIso i hi.le) y
  have hcomm : ∀ x : ↥(S.aliveScheme i),
      (S'.aliveι i).base (((P.aliveIso i hi.le).hom).base x)
        = (P.levelMap i hi.le).base ((S.aliveι i).base x) := fun x =>
    congrArg (fun g : S.aliveScheme i ⟶ S'.level i => g.base x)
      (P.aliveIso_hom_aliveι i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.levelMap i hi.le)).injective
  have hsupp := P.support_ambientCenter_eq_image i hi
  simp only [ChartSetup.mem_frozenComponents]
  refine and_congr (mem_irreducibleComponents_iff_image (⇑((P.aliveIso i hi.le).hom))
    (⇑((P.aliveIso i hi.le).inv)) (P.aliveIso i hi.le).hom.base.hom.continuous
    (P.aliveIso i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.aliveι i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.aliveι i).base (((P.aliveIso i hi.le).hom).base x)
        ∈ ((S'.ambientCenter i).support : Set ↥(S'.level i)) :=
      h ⟨((P.aliveIso i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    have hweq' : (P.levelMap i hi.le).base w
        = (P.levelMap i hi.le).base ((S.aliveι i).base x) := hweq.trans (hcomm x)
    have hwx : w = (S.aliveι i).base x := hinj hweq'
    rwa [hwx] at hw

private theorem sUnion_eq_image_sUnion {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hyC⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, hyC, rfl⟩⟩

theorem frozenLocus_eq_image (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    S'.frozenLocus i = ⇑((P.aliveIso i hi.le).hom) '' S.frozenLocus i := by
  have hsurj : Function.Surjective ⇑((P.aliveIso i hi.le).hom) :=
    (Scheme.homeoOfIso (P.aliveIso i hi.le)).surjective
  rw [S'.frozenLocus_eq i, S.frozenLocus_eq i]
  exact sUnion_eq_image_sUnion _ hsurj _ _
    (fun C => P.mem_frozenComponents_iff i hi C)

private theorem image_hom_eq_preimage_inv {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem frozenLocus_eq_preimage_inv (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    S'.frozenLocus i = ⇑((P.aliveIso i hi.le).inv) ⁻¹' S.frozenLocus i :=
  (P.frozenLocus_eq_image i hi).trans
    (image_hom_eq_preimage_inv (P.aliveIso i hi.le) (S.frozenLocus i))

theorem preimage_frozenLocus (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    ⇑((P.aliveIso i hi.le).hom) ⁻¹' S'.frozenLocus i = S.frozenLocus i := by
  rw [P.frozenLocus_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.aliveIso i hi.le)).injective

theorem coe_frozenClosed_eq_image (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) =
      ⇑((P.aliveIso i hi.le).hom) '' (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) := by
  have h1 : (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) = closure (S'.frozenLocus i) := rfl
  have h2 : (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) = closure (S.frozenLocus i) := rfl
  rw [h1, h2, P.frozenLocus_eq_image i hi]
  exact ((Scheme.homeoOfIso (P.aliveIso i hi.le)).image_closure (S.frozenLocus i)).symm

theorem preimage_coe_frozenClosed (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    ⇑((P.aliveIso i hi.le).hom) ⁻¹' (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) =
      (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) := by
  rw [P.coe_frozenClosed_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.aliveIso i hi.le)).injective

theorem comap_frozenIdeal (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.len) :
    (S'.frozenIdeal i).comap (P.aliveIso i hi.le).hom = S.frozenIdeal i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.aliveScheme i) :=
    S'.noetherianSpace_aliveScheme_of_le i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.aliveScheme i) :=
    S.noetherianSpace_aliveScheme_of_le i (P.le_len hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.aliveScheme i) :=
    S'.isReduced_aliveScheme_of_le i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.aliveScheme i) :=
    S.isReduced_aliveScheme_of_le i (P.le_len hi.le)
  have hfl : AlgebraicGeometry.Flat (P.aliveIso i hi.le).hom := inferInstance
  have hS : S'.frozenComponents i ⊆ irreducibleComponents ↥(S'.aliveScheme i) :=
    fun C hC => ((S'.mem_frozenComponents i C).mp hC).1
  have hZ : (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) = ⋃₀ (S'.frozenComponents i) :=
    (S'.frozenClosed_coe i).trans (S'.frozenLocus_eq i)
  have hZ' : (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) =
      ⇑((P.aliveIso i hi.le).hom).base ⁻¹' (⋃₀ (S'.frozenComponents i)) := by
    rw [← hZ]
    exact (P.preimage_coe_frozenClosed i hi).symm
  rw [S'.frozenIdeal_eq i, S.frozenIdeal_eq i]
  exact comap_vanishingIdeal_sUnion (P.aliveIso i hi.le).hom hS hZ hZ'

private theorem exists_subschemeIso_of_comap_eq {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem exists_frozenIso (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.len) :
    ∃ e : S.frozenScheme i ≅ S'.frozenScheme i,
      e.hom ≫ S'.frozenι i = S.frozenι i ≫ (P.aliveIso i hi.le).hom := by
  exact exists_subschemeIso_of_comap_eq (P.aliveIso i hi.le) (S.frozenIdeal i)
    (S'.frozenIdeal i) (P.comap_frozenIdeal i hi)

def frozenIso (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.len) : S.frozenScheme i ≅ S'.frozenScheme i :=
  (P.exists_frozenIso i hi).choose

@[reassoc]
theorem frozenIso_hom_frozenι (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.len) :
    (P.frozenIso i hi).hom ≫ S'.frozenι i = S.frozenι i ≫ (P.aliveIso i hi.le).hom :=
  (P.exists_frozenIso i hi).choose_spec

theorem preimage_frozenCompl (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (P.aliveIso i hi.le).hom ⁻¹ᵁ (S'.frozenCompl i) = S.frozenCompl i := by
  have h : ⇑((P.aliveIso i hi.le).hom) ⁻¹' (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) =
      (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) := P.preimage_coe_frozenClosed i hi
  have h2 : ⇑((P.aliveIso i hi.le).hom) ⁻¹'
      ((↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i))ᶜ) =
      ((↑(S.frozenClosed i) : Set ↥(S.aliveScheme i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem coe_frozenCompl_eq_image (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (↑(S'.frozenCompl i) : Set ↥(S'.aliveScheme i)) =
      ⇑((P.aliveIso i hi.le).hom) '' (↑(S.frozenCompl i) : Set ↥(S.aliveScheme i)) := by
  have key : (↑(S'.frozenClosed i) : Set ↥(S'.aliveScheme i)) =
      ⇑((P.aliveIso i hi.le).inv) ⁻¹' (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)) :=
    (P.coe_frozenClosed_eq_image i hi).trans
      (image_hom_eq_preimage_inv (P.aliveIso i hi.le)
        (↑(S.frozenClosed i) : Set ↥(S.aliveScheme i)))
  rw [S'.frozenCompl_coe i, S.frozenCompl_coe i, key,
    image_hom_eq_preimage_inv (P.aliveIso i hi.le)
      ((↑(S.frozenClosed i) : Set ↥(S.aliveScheme i))ᶜ),
    Set.preimage_compl]

theorem comap_ambientCenterTrace (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (S'.ambientCenterTrace i).comap (P.aliveIso i hi.le).hom = S.ambientCenterTrace i := by
  have hmap : S'.ambientCenter i = (S.ambientCenter i).map (P.levelMap i hi.le) := by
    rw [P.ambientCenter_eq i hi, map_eq_imageIdeal]
  simp only [ChartSetup.ambientCenterTrace_eq]
  rw [← Scheme.IdealSheafData.comap_comp, P.aliveIso_hom_aliveι i hi.le,
    Scheme.IdealSheafData.comap_comp, hmap, Desingularization.Blowup.comap_map_of_isClosedImmersion]

private theorem exists_isIso_of_preimage_opens_eq {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have hfwd : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have hbwd : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact hfwd _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine hbwd _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem comap_aliveCenter (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (S'.aliveCenter i).comap (P.aliveIso i hi.le).hom = S.aliveCenter i := by
  have hns' : TopologicalSpace.NoetherianSpace ↥(S'.aliveScheme i) :=
    S'.noetherianSpace_aliveScheme_of_le i hi.le
  have hnU : TopologicalSpace.NoetherianSpace ↥((S'.frozenCompl i).toScheme) :=
    Desingularization.Blowup.noetherianSpace_toScheme (S'.aliveScheme i) (S'.frozenCompl i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.frozenCompl i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.aliveIso i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, hψc⟩ := exists_isIso_of_preimage_opens_eq (P.aliveIso i hi.le) (S.frozenCompl i)
    (S'.frozenCompl i) (P.preimage_frozenCompl i hi)
  have := hψ
  have H : IsPullback ψ (S.frozenCompl i).ι (S'.frozenCompl i).ι (P.aliveIso i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨hψc⟩
  have key := comap_map_of_isPullback H
    ((S'.ambientCenterTrace i).comap (S'.frozenCompl i).ι)
  have hW : ((S'.ambientCenterTrace i).comap (S'.frozenCompl i).ι).comap ψ
      = (S.ambientCenterTrace i).comap (S.frozenCompl i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hψc, Scheme.IdealSheafData.comap_comp,
      P.comap_ambientCenterTrace i hi]
  rw [hW] at key
  have hS' : S'.aliveCenter i
      = ((S'.ambientCenterTrace i).comap (S'.frozenCompl i).ι).map (S'.frozenCompl i).ι :=
    (S'.aliveCenter_eq i).trans (map_eq_ker_subschemeι_comp _ _).symm
  have hS : S.aliveCenter i
      = ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).map (S.frozenCompl i).ι :=
    (S.aliveCenter_eq i).trans (map_eq_ker_subschemeι_comp _ _).symm
  rw [hS', hS]
  exact key

end ChartPushforward

end Hironaka

end
