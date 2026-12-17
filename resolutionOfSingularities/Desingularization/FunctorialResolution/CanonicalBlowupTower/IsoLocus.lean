import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Mathlib.RingTheory.RegularLocalRing.Defs
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution.Ingredients

theorem isReduced_of_isNormal {X : Scheme.{u}} (h : IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (h x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

private theorem exists_isMaximalPoint_specializes {X : Scheme.{u}} (x : X) :
    ∃ η : X, IsMaximalPoint η ∧ η ⤳ x := by
  have hC := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  refine ⟨η, fun y hy => ?_, ?_⟩
  · have h1 : irreducibleComponent x ⊆ closure {y} := by
      rw [← hη.def]
      exact hy.closure_subset
    have h2 : closure {y} = irreducibleComponent x :=
      Maximal.eq_of_superset hC isIrreducible_singleton.closure h1
    exact (inseparable_iff_closure_eq.mpr (h2.trans hη.def.symm)).eq
  · rw [specializes_iff_mem_closure, hη.def]
    exact mem_irreducibleComponent

theorem dense_of_isMaximalPoint {X : Scheme.{u}} [IsLocallyNoetherian X] (O : X.Opens)
    (h : ∀ x : X, IsMaximalPoint x → x ∈ O) : Dense (O : Set X) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨η, hη, hx⟩ := exists_isMaximalPoint_specializes x
  exact hx.mem_closed isClosed_closure (subset_closure (h η hη))

theorem hom_eq_of_isMaximalPoint {X N S : Scheme.{u}} [IsReduced X] [IsLocallyNoetherian X] (q : N ⟶ S) [IsSeparated q]
    (D : S.Opens) [IsIso (q ∣_ D)] {g₁ g₂ : X ⟶ N} (hg : g₁ ≫ q = g₂ ≫ q)
    (hD : ∀ x : X, IsMaximalPoint x → (g₁ ≫ q) x ∈ D) : g₁ = g₂ := by
  let U : X.Opens := (g₁ ≫ q) ⁻¹ᵁ D
  have hU : Dense (U : Set X) := dense_of_isMaximalPoint U hD
  have : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hU⟩
  have hr : ∀ g : X ⟶ N, g ≫ q = g₁ ≫ q → Set.range (U.ι ≫ g) ⊆ Set.range (q ⁻¹ᵁ D).ι := by
    rintro g hg' _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : (g₁ ≫ q) (U.ι x) ∈ D := x.2
    rw [← hg'] at hx
    exact hx
  have key : U.ι ≫ g₁ = U.ι ≫ g₂ := by
    rw [← IsOpenImmersion.lift_fac (q ⁻¹ᵁ D).ι (U.ι ≫ g₁) (hr g₁ rfl),
      ← IsOpenImmersion.lift_fac (q ⁻¹ᵁ D).ι (U.ι ≫ g₂) (hr g₂ hg.symm)]
    congr 1
    rw [← cancel_mono (q ∣_ D ≫ D.ι), morphismRestrict_ι, ← Category.assoc, ← Category.assoc,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hg]
  exact ext_of_isDominant_of_isSeparated q hg U.ι key

private theorem isIso_of_isPullback_restrict {X Y P Z : Scheme.{u}} (p : X ⟶ Y) (V : Y.Opens)
    [IsIso (p ∣_ V)] {a : P ⟶ X} {b : P ⟶ Z} {c : Z ⟶ V} (h : IsPullback a b p (c ≫ V.ι)) :
    IsIso b := by
  have r : IsPullback (p ⁻¹ᵁ V).ι (p ∣_ V) p V.ι := (isPullback_morphismRestrict p V).flip
  have hw : a ≫ p = (b ≫ c) ≫ V.ι := by rw [h.w, Category.assoc]
  have h' : IsPullback (r.lift a (b ≫ c) hw ≫ (p ⁻¹ᵁ V).ι) b p (c ≫ V.ι) := by
    rwa [r.lift_fst]
  have hm : IsPullback (r.lift a (b ≫ c) hw) b (p ∣_ V) c := IsPullback.of_right h' (r.lift_snd _ _ _) r
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u}) hm
    (show IsIso (p ∣_ V) from inferInstance)

theorem isIso_restrict_of_isPullback' {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {t : X' ⟶ Y'} {p : X ⟶ Y}
    {g : Y' ⟶ Y} (h : IsPullback g' t p g) (V : Y.Opens) [IsIso (p ∣_ V)] (W : Y'.Opens) (hW : W ≤ g ⁻¹ᵁ V) :
    IsIso (t ∣_ W) := by
  have e : W.ι ≫ g = (Y'.homOfLE hW ≫ g ∣_ V) ≫ V.ι := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hP : IsPullback ((t ⁻¹ᵁ W).ι ≫ g') (t ∣_ W) p ((Y'.homOfLE hW ≫ g ∣_ V) ≫ V.ι) := by
    rw [← e]
    exact (isPullback_morphismRestrict t W).flip.paste_horiz h
  exact isIso_of_isPullback_restrict p V hP

theorem isIso_restrict_of_isPullback {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {t : X' ⟶ Y'} {p : X ⟶ Y}
    {g : Y' ⟶ Y} (h : IsPullback g' t p g) (V : Y.Opens) [IsIso (p ∣_ V)] : IsIso (t ∣_ (g ⁻¹ᵁ V)) := by
  exact isIso_restrict_of_isPullback' h V _ le_rfl

theorem isIso_restrict_mono {X Y : Scheme.{u}} (f : X ⟶ Y) {V W : Y.Opens} (hWV : W ≤ V) [IsIso (f ∣_ V)] :
    IsIso (f ∣_ W) := by
  have hP : IsPullback (f ⁻¹ᵁ W).ι (f ∣_ W) f (Y.homOfLE hWV ≫ V.ι) := by
    rw [Scheme.homOfLE_ι]
    exact (isPullback_morphismRestrict f W).flip
  exact isIso_of_isPullback_restrict f V hP

theorem mem_of_isMaximalPoint_of_mem_closure {X : Scheme.{u}} [IsLocallyNoetherian X] {O : Set X} (hO : IsOpen O)
    {η : X} (hη : IsMaximalPoint η) (hc : η ∈ closure O) : η ∈ O := by
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := η) trivial
  have : IsAffine U := hU
  have : IsNoetherian (U : Scheme.{u}) := {}
  have : TopologicalSpace.NoetherianSpace (U : Scheme.{u}) := IsNoetherian.noetherianSpace
  let η' : (U : Scheme.{u}) := ⟨η, hηU⟩
  have hmax : ∀ y : (U : Scheme.{u}), y ⤳ η' → y = η' := fun y hy =>
    Subtype.ext (hη _ (hy.map continuous_subtype_val))
  set C := irreducibleComponent η'
  have hC : C ∈ irreducibleComponents (U : Scheme.{u}) := irreducibleComponent_mem_irreducibleComponents η'
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have hζη : ζ = η' := hmax ζ (by rw [specializes_iff_mem_closure, hζ.def]; exact mem_irreducibleComponent)
  have hCη : closure {η'} = C := hζη ▸ hζ.def
  let T : Set (U : Scheme.{u}) := ⋃₀ (irreducibleComponents (U : Scheme.{u}) \ {C})
  have hT : IsClosed T := by
    show IsClosed (⋃₀ (irreducibleComponents (U : Scheme.{u}) \ {C}))
    rw [Set.sUnion_eq_biUnion]
    exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset).isClosed_biUnion
      fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  have hηT : η' ∉ T := by
    rintro ⟨Z, ⟨hZ, hZC⟩, hηZ⟩
    have hCZ : C ⊆ Z := hCη ▸ closure_minimal (Set.singleton_subset_iff.mpr hηZ)
      (isClosed_of_mem_irreducibleComponents Z hZ)
    exact hZC (Maximal.eq_of_superset hC hZ.1 hCZ)
  have hopen : IsOpen (U.ι '' Tᶜ : Set X) := U.ι.isOpenEmbedding.isOpenMap _ hT.isOpen_compl
  obtain ⟨_, ⟨w, hwT, rfl⟩, hwO⟩ := mem_closure_iff.mp hc _ hopen ⟨η', hηT, rfl⟩
  have hwC : w ∈ C := by
    by_contra hwC
    apply hwT
    refine ⟨irreducibleComponent w, ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩,
      mem_irreducibleComponent⟩
    rintro hw
    exact hwC (hw ▸ mem_irreducibleComponent)
  have hsp : η' ⤳ w := by rw [specializes_iff_mem_closure, hCη]; exact hwC
  exact (hsp.map U.ι.continuous).mem_open hO hwO

theorem exists_iso_locus_of_isNormalizedBlowup {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] {f : X ⟶ S}
    {I : S.IdealSheafData} (h : IsNormalizedBlowup f I) :
    ∃ D : S.Opens, IsIso (f ∣_ D) ∧ ∀ η : S, IsMaximalPoint η → η ∈ Set.range f → η ∈ D := by
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isNormalizedBlowup h
  have hcart := Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h
  obtain ⟨B, b, ν, hb, hνb, -, -, U, -, hνU, hUp⟩ := h
  have : IsIso (ν ∣_ U) := hνU
  let S₀ : S.Opens := ⟨(I.support : Set S)ᶜ, I.support.isClosed.isOpen_compl⟩
  have : IsIso (b ∣_ S₀) :=
    Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support hb S₀ (fun x hx => hx)
  let φ : (b ⁻¹ᵁ S₀ : Scheme.{u}) ⟶ S := (b ⁻¹ᵁ S₀).ι ≫ b
  have : IsOpenImmersion φ := by
    show IsOpenImmersion ((b ⁻¹ᵁ S₀).ι ≫ b)
    rw [← morphismRestrict_ι]
    infer_instance
  have hDset : b '' ((U : Set B) ∩ b ⁻¹' (S₀ : Set S)) = φ '' ((b ⁻¹ᵁ S₀).ι ⁻¹' (U : Set B)) := by
    ext s
    constructor
    · rintro ⟨β, ⟨hβU, hβS⟩, rfl⟩
      exact ⟨⟨β, hβS⟩, hβU, rfl⟩
    · rintro ⟨β, hβU, rfl⟩
      exact ⟨β.1, ⟨hβU, β.2⟩, rfl⟩
  let D : S.Opens := ⟨b '' ((U : Set B) ∩ b ⁻¹' (S₀ : Set S)), by
    rw [hDset]
    exact φ.isOpenEmbedding.isOpenMap _ ((b ⁻¹ᵁ S₀).ι.continuous.isOpen_preimage _ U.isOpen)⟩
  have hDS : ∀ s ∈ D, s ∉ I.support := by
    rintro s ⟨β, ⟨-, hβS⟩, rfl⟩
    exact hβS
  have hbD : IsIso (b ∣_ D) :=
    Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support hb D hDS
  have hle : b ⁻¹ᵁ D ≤ U := by
    intro β hβ
    obtain ⟨β', ⟨hβ'U, hβ'S⟩, e⟩ := hβ
    have hβS : b β ∈ S₀ := e ▸ hβ'S
    have : (⟨β', hβ'S⟩ : (b ⁻¹ᵁ S₀ : Scheme.{u})) = ⟨β, hβS⟩ := φ.isOpenEmbedding.injective e
    have h2 : β' = β := congrArg Subtype.val this
    exact h2 ▸ hβ'U
  have hνD : IsIso (ν ∣_ (b ⁻¹ᵁ D)) := isIso_restrict_mono ν hle
  refine ⟨D, ?_, ?_⟩
  · rw [← hνb, morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hνD hbD
  · rintro η hη ⟨x₀, rfl⟩
    obtain ⟨x, hx, hxx₀⟩ := exists_isMaximalPoint_specializes x₀
    rw [← hη _ (hxx₀.map f.continuous)]
    have hxU : x ∈ (ν ⁻¹ᵁ U : Set X) :=
      mem_of_isMaximalPoint_of_mem_closure (ν ⁻¹ᵁ U).isOpen hx (by rw [hUp.closure_eq]; trivial)
    have hxI : x ∈ ((I.comap f).support : Set X)ᶜ :=
      mem_of_isMaximalPoint_of_mem_closure (I.comap f).support.isClosed.isOpen_compl hx
        (by rw [(Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isEffectiveCartier hcart).closure_eq]; trivial)
    have hfx : f x ∉ I.support := fun hm =>
      hxI (Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.mpr hm)
    have hfx' : f x = b (ν x) := by rw [← hνb]; rfl
    refine ⟨ν x, ⟨hxU, ?_⟩, hfx'.symm⟩
    show b (ν x) ∉ I.support
    rw [← hfx']
    exact hfx

theorem exists_iso_locus_containing_maximal_points {k : Type u} [Field k] {j : ℕ} (R : Desingularization.FunctorialResolution.FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) :
    ∃ Rg : Y.scheme.Opens, IsIso ((R.T Y).toBase j ∣_ Rg) ∧ ∀ η : Y.scheme, IsMaximalPoint η → η ∈ Rg := by
  obtain ⟨Rg, -, hR⟩ := R.ok Y
  obtain ⟨-, -, -, -, -, -, hiso⟩ := hR j
  obtain ⟨-, -, -, -, -, hd0, -⟩ := hR 0
  refine ⟨Rg, hiso, fun η hη => ?_⟩
  have : LocallyOfFiniteType Y.structureMap := Y.locally_of_finite_type
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have : IsIso ((R.T Y).toBase 0) := (R.T Y).isIso_toBase_zero
  have hsurj : Function.Surjective ((R.T Y).toBase 0) := Scheme.Hom.surjective _
  have hd : Dense (Rg : Set Y.scheme) := by
    have := hsurj.denseRange.dense_image ((R.T Y).toBase 0).continuous hd0
    rwa [Scheme.Hom.coe_preimage, Set.image_preimage_eq _ hsurj] at this
  exact mem_of_isMaximalPoint_of_mem_closure Rg.isOpen hη (by rw [hd.closure_eq]; trivial)

end Desingularization.FunctorialResolution.CanonicalBlowupTower
