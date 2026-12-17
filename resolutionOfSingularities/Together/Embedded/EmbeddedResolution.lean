import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.StatementFive
import Together.Embedded.ELeaves
import Together.Embedded.FinalParts.Defs
import Together.Embedded.PLeaves.Snc
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Together.Embedded.FourChain

open Desingularization

def fourChainObj (M M₁ M₂ M₃ W : Scheme.{u}) : ℕ → Scheme.{u}
  | 0 => M
  | 1 => M₁
  | 2 => M₂
  | 3 => M₃
  | _ + 4 => W

def fourChainMap {M M₁ M₂ M₃ W : Scheme.{u}} (p₁ : M₁ ⟶ M) (p₂ : M₂ ⟶ M₁) (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) :
    ∀ n, fourChainObj M M₁ M₂ M₃ W (n + 1) ⟶ fourChainObj M M₁ M₂ M₃ W n
  | 0 => p₁
  | 1 => p₂
  | 2 => p₃
  | 3 => p₄
  | _ + 4 => 𝟙 W

def fourChainCenter {M M₁ M₂ M₃ W : Scheme.{u}} (a₁ : M.IdealSheafData) (a₂ : M₁.IdealSheafData)
    (a₃ : M₂.IdealSheafData) (a₄ : M₃.IdealSheafData) :
    ∀ n, (fourChainObj M M₁ M₂ M₃ W n).IdealSheafData
  | 0 => a₁
  | 1 => a₂
  | 2 => a₃
  | 3 => a₄
  | _ + 4 => ⊤

noncomputable def fourBlowupSequence {M M₁ M₂ M₃ W : Scheme.{u}} (p₁ : M₁ ⟶ M) (p₂ : M₂ ⟶ M₁)
    (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) (a₁ : M.IdealSheafData) (a₂ : M₁.IdealSheafData)
    (a₃ : M₂.IdealSheafData) (a₄ : M₃.IdealSheafData)
    (h₁ : IsBlowup p₁ a₁) (h₂ : IsBlowup p₂ a₂) (h₃ : IsBlowup p₃ a₃) (h₄ : IsBlowup p₄ a₄) :
    BlowupSequence M where
  length := 4
  tower := Functor.ofOpSequence (fourChainMap p₁ p₂ p₃ p₄)
  isoZero := Iso.refl M
  center := fourChainCenter (W := W) a₁ a₂ a₃ a₄
  isBlowup i hi := by
    rw [show (homOfLE (Nat.le_succ i)) = homOfLE (Nat.le_add_right i 1) from rfl,
      Functor.ofOpSequence_map_homOfLE_succ]
    match i, hi with
    | 0, _ => exact h₁
    | 1, _ => exact h₂
    | 2, _ => exact h₃
    | 3, _ => exact h₄

theorem fourBlowupSequence_topMap {M M₁ M₂ M₃ W : Scheme.{u}} (p₁ : M₁ ⟶ M) (p₂ : M₂ ⟶ M₁)
    (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) (a₁ : M.IdealSheafData) (a₂ : M₁.IdealSheafData)
    (a₃ : M₂.IdealSheafData) (a₄ : M₃.IdealSheafData)
    (h₁ : IsBlowup p₁ a₁) (h₂ : IsBlowup p₂ a₂) (h₃ : IsBlowup p₃ a₃) (h₄ : IsBlowup p₄ a₄) :
    (fourBlowupSequence p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄).topMap = p₄ ≫ p₃ ≫ p₂ ≫ p₁ := by
  change (((p₄ ≫ p₃) ≫ p₂) ≫ p₁) ≫ 𝟙 M = _
  simp

theorem fourBlowupSequence_centersOver {M M₁ M₂ M₃ W : Scheme.{u}} (p₁ : M₁ ⟶ M) (p₂ : M₂ ⟶ M₁)
    (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) (a₁ : M.IdealSheafData) (a₂ : M₁.IdealSheafData)
    (a₃ : M₂.IdealSheafData) (a₄ : M₃.IdealSheafData)
    (h₁ : IsBlowup p₁ a₁) (h₂ : IsBlowup p₂ a₂) (h₃ : IsBlowup p₃ a₃) (h₄ : IsBlowup p₄ a₄) (S : Set M)
    (s₁ : (a₁.support : Set M) ⊆ S) (s₂ : (a₂.support : Set M₁) ⊆ p₁.base ⁻¹' S)
    (s₃ : (a₃.support : Set M₂) ⊆ (p₂ ≫ p₁).base ⁻¹' S)
    (s₄ : (a₄.support : Set M₃) ⊆ (p₃ ≫ p₂ ≫ p₁).base ⁻¹' S) :
    (fourBlowupSequence p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄).CentersOver S := by
  intro i hi x hx
  match i, hi with
  | 0, _ =>
    change (𝟙 M ≫ 𝟙 M).base x ∈ S
    rw [Category.comp_id]
    exact s₁ hx
  | 1, _ =>
    change (p₁ ≫ 𝟙 M).base x ∈ S
    rw [Category.comp_id]
    exact s₂ hx
  | 2, _ =>
    change ((p₂ ≫ p₁) ≫ 𝟙 M).base x ∈ S
    rw [Category.comp_id]
    exact s₃ hx
  | 3, _ =>
    change (((p₃ ≫ p₂) ≫ p₁) ≫ 𝟙 M).base x ∈ S
    rw [Category.comp_id, Category.assoc]
    exact s₄ hx

theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V V' : Y.Opens} (h : V' ≤ V)
    (hf : IsIso (f ∣_ V)) : IsIso (f ∣_ V') := by
  have h1 : IsIso ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ V')) := inferInstance
  have h2 := (MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ V'))
  have h3 : V.ι ''ᵁ (V.ι ⁻¹ᵁ V') = V' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  have h4 : IsIso (f ∣_ (V.ι ''ᵁ (V.ι ⁻¹ᵁ V'))) := h2.mp h1
  rw [h3] at h4
  exact h4

theorem isIso_morphismRestrict_comp_four {M M₁ M₂ M₃ W : Scheme.{u}} (p₁ : M₁ ⟶ M) (p₂ : M₂ ⟶ M₁)
    (p₃ : M₃ ⟶ M₂) (p₄ : W ⟶ M₃) (U : M.Opens) (h₁ : IsIso (p₁ ∣_ U)) (h₂ : IsIso (p₂ ∣_ p₁ ⁻¹ᵁ U))
    (h₃ : IsIso (p₃ ∣_ p₂ ⁻¹ᵁ p₁ ⁻¹ᵁ U)) (h₄ : IsIso (p₄ ∣_ p₃ ⁻¹ᵁ p₂ ⁻¹ᵁ p₁ ⁻¹ᵁ U)) :
    IsIso ((p₄ ≫ p₃ ≫ p₂ ≫ p₁) ∣_ U) := by
  have h₂' : IsIso (p₂ ∣_ p₁ ⁻¹ᵁ U) := h₂
  have h₃' : IsIso (p₃ ∣_ (p₂ ≫ p₁) ⁻¹ᵁ U) := h₃
  have h₄' : IsIso (p₄ ∣_ (p₃ ≫ p₂ ≫ p₁) ⁻¹ᵁ U) := h₄
  rw [morphismRestrict_comp, morphismRestrict_comp, morphismRestrict_comp]
  exact IsIso.comp_isIso' h₄' (IsIso.comp_isIso' h₃' (IsIso.comp_isIso' h₂' h₁))

theorem isIso_restrict_compl_of_support_subset {M M' Y : Scheme.{u}} (q : M' ⟶ M) (p : Y ⟶ M')
    (a : M'.IdealSheafData) (Z : Set M) (hZ : IsClosed Z) (ha : (a.support : Set M') ⊆ q.base ⁻¹' Z)
    (hp : IsIso (p ∣_ a.support.compl)) :
    IsIso (p ∣_ q ⁻¹ᵁ (⟨Zᶜ, hZ.isOpen_compl⟩ : M.Opens)) := by
  refine isIso_morphismRestrict_of_le p ?_ hp
  intro x hx hxa
  exact hx (ha hxa)

end Together.Embedded.FourChain

namespace Together.Embedded

open Desingularization FourChain

theorem blowupSequenceOfFour : BlowupSequenceOfFour.{u} := by
  intro M E X Z M₁ M₂ M₃ W a₁ p₁ a₂ p₂ a₃ p₃ a₄ p₄ h₁ h₂ h₃ h₄ s₁ s₂ s₃ s₄ hres
  refine ⟨fourBlowupSequence p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄,
    fourBlowupSequence_centersOver p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ _ s₁ s₂ s₃ s₄, ?_⟩
  rw [fourBlowupSequence_topMap]
  exact hres

theorem embeddedResolutionAssembly : EmbeddedResolutionAssembly.{u} := by
  intro hMin hX hLift hReady hUnif hDil hSec hAsm hSeq hSLR hBE hBC hBP M hQ hReg E X Z hE hZX hdense hgood
  have hset : EmbeddedSetting M E X Z := ⟨hQ, hReg, hE, hZX, hdense, hgood⟩
  obtain ⟨Φ, hΦX, hΦZ, hΦm⟩ := hMin M E X Z hset
  obtain ⟨Θ, X₁, Y, ρ₁, J₁, ρ₂, hXS⟩ := hX hSLR hBE hBC hBP M E X Z hset Φ hΦX hΦZ
  obtain ⟨M₁, M₂, a₁, p₁, a₂, p₂, j, hL, ha₁, ha₂⟩ :=
    hLift hSLR hBE hBC hBP M E X Z hset Φ hΦX hΦZ Θ X₁ Y ρ₁ J₁ ρ₂ hXS
  have hnear := hReady M E X Z hset Φ hΦX hΦZ hΦm Θ X₁ Y ρ₁ J₁ ρ₂ hXS M₁ M₂ a₁ p₁ a₂ p₂ j hL
  obtain ⟨hb₁, hb₂, hLN, hC, hiso, hcart, -, -, -⟩ := hL
  obtain ⟨K, H, hKH⟩ := hUnif M E X Z M₂ (p₂ ≫ p₁) hC hnear
  obtain ⟨M₃, p₃, hb₃⟩ := hBE M₂ ((Scheme.IdealSheafData.vanishingIdeal X).comap (p₂ ≫ p₁) ⊔
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₂ ≫ p₁)) ^ (K + H + 2))
  obtain ⟨hd, hiso3, hcart3, hgood3⟩ :=
    hDil hSLR hBE hBC hBP M E X Z hset M₂ (p₂ ≫ p₁) hLN hiso hcart K H hKH M₃ p₃ hb₃
  have h3 : IsThirdStage E X Z a₁ p₁ a₂ p₂ _ p₃ := ⟨hb₁, hb₂, hb₃, ha₁, ha₂, hd, hiso3, hcart3, hgood3⟩
  obtain ⟨W, p₄, J₄, J₄', hslr, hb₄, hJ₄', -⟩ :=
    hSec hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ _ p₃ h3
  have hres := hAsm hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ W a₁ p₁ a₂ p₂ _ p₃ p₄ J₄ J₄' h3 hslr hb₄ hJ₄'
  exact hSeq M E X Z M₁ M₂ M₃ W a₁ p₁ a₂ p₂ _ p₃ J₄' p₄ hb₁ hb₂ hb₃ hb₄ ha₁ ha₂ hd hJ₄' hres

end Together.Embedded

namespace Together.Embedded.Stages

open Desingularization

theorem isNoetherian_of_isProper {X Y : Scheme.{u}} [IsNoetherian Y] (f : X ⟶ Y) [IsProper f] :
    IsNoetherian X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  {}

theorem isIso_restrict_compl_support_of_isBlowup {Y W : Scheme.{u}} (p : W ⟶ Y) (a : Y.IdealSheafData)
    (h : IsBlowup p a) : IsIso (p ∣_ a.support.compl) :=
  Desingularization.Blowup.blowupIsIsoOffCenter Y W p a h

theorem comap_hom_span_iso {A B : CommRingCat.{u}} (e : A ≅ B) (s : Set B) :
    Ideal.comap e.hom.hom (Ideal.span s) = Ideal.span (e.inv.hom '' s) := by
  have h : Ideal.comap e.hom.hom (Ideal.span s) = Ideal.map e.inv.hom (Ideal.span s) := by
    apply le_antisymm
    · intro a ha
      have : a = e.inv.hom (e.hom.hom a) := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ ha
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have : e.hom.hom (e.inv.hom b) = b := by
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
      rw [this]
      exact hb
  rw [h, Ideal.map_span]

def GoodIdealsAt {M : Scheme.{u}} (D K : M.IdealSheafData) (x : M) : Prop :=
  ∃ (U : M.affineOpens) (hx : x ∈ U.1) (n : ℕ) (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n)),
    Disjoint S T ∧
      IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)) ∧
      D.ideal U = Ideal.span {∏ i ∈ S, f i} ∧
      K.ideal U = Ideal.span (f '' (T : Set (Fin n)))

theorem goodAt_iff {M : Scheme.{u}} (E X : Closeds M) (x : M) :
    GoodAt E X x ↔ GoodIdealsAt (Scheme.IdealSheafData.vanishingIdeal E)
      (Scheme.IdealSheafData.vanishingIdeal X) x := Iff.rfl

theorem goodIdealsAt_comap_iff {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (D K : Y.IdealSheafData) (y' : Y') :
    GoodIdealsAt (D.comap g) (K.comap g) y' ↔ GoodIdealsAt D K (g.base y') := by
  let e : Y.presheaf.stalk (g.base y') ≃+* Y'.presheaf.stalk y' :=
    (asIso (g.stalkMap y')).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨U', hy', n, f', S, T, hST, hrsop, hD, hK⟩
    let W : Y.affineOpens := ⟨g ''ᵁ U'.1, U'.2.image_of_isOpenImmersion g⟩
    have hyW : g.base y' ∈ W.1 := snc_mem_image g U'.1 y' hy'
    refine ⟨W, hyW, n, fun i => (g.appIso U'.1).inv (f' i), S, T, hST, ?_, ?_, ?_⟩
    · have key : (fun i => Y.presheaf.germ W.1 (g.base y') hyW ((g.appIso U'.1).inv (f' i))) =
          fun i => e.symm (Y'.presheaf.germ U'.1 y' hy' (f' i)) := by
        funext i
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        change g.stalkMap y' (Y.presheaf.germ (g ''ᵁ U'.1) (g.base y') hyW _) = _
        rw [snc_stalkMap_germ_image g U'.1 y' hy' hyW]
        simp
      rw [key]
      exact snc_isRegularSystemOfParameters_map_ringEquiv e.symm hrsop
    · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion D g U'
      rw [hD] at h1
      have h2 : D.ideal W = Ideal.comap (g.appIso U'.1).hom.hom (Ideal.span {∏ i ∈ S, f' i}) := by
        rw [h1, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          Ideal.comap_id]
      rw [h2, snc_comap_hom_span_singleton, map_prod]
    · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion K g U'
      rw [hK] at h1
      have h2 : K.ideal W = Ideal.comap (g.appIso U'.1).hom.hom (Ideal.span (f' '' (T : Set (Fin n)))) := by
        rw [h1, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          Ideal.comap_id]
      rw [h2, comap_hom_span_iso, Set.image_image]
  · rintro ⟨U, hy, n, f, S, T, hST, hrsop, hD, hK⟩
    obtain ⟨U', hU'aff, hyU', hU'le⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens
        (show y' ∈ g ⁻¹ᵁ U.1 from hy)
    let W : Y.affineOpens := ⟨g ''ᵁ U', IsAffineOpen.image_of_isOpenImmersion hU'aff g⟩
    have hWU : W ≤ U := by
      rintro _ ⟨a, ha, rfl⟩
      exact hU'le ha
    refine ⟨⟨U', hU'aff⟩, hyU', n,
      fun i => (g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)), S, T, hST, ?_, ?_, ?_⟩
    · have key : (fun i => Y'.presheaf.germ U' y' hyU'
            ((g.appIso U').hom (Y.presheaf.map (homOfLE hWU).op (f i)))) =
          fun i => e (Y.presheaf.germ U.1 (g.base y') hy (f i)) := by
        funext i
        rw [← snc_stalkMap_germ_image g U' y' hyU' (snc_mem_image g U' y' hyU')]
        change _ = g.stalkMap y' _
        congr 1
        exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
      rw [key]
      exact snc_isRegularSystemOfParameters_map_ringEquiv e hrsop
    · have hDW : D.ideal W = Ideal.span {∏ i ∈ S, Y.presheaf.map (homOfLE hWU).op (f i)} := by
        rw [← D.map_ideal hWU, hD, Ideal.map_span, Set.image_singleton, map_prod]
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      change Ideal.comap _ (D.ideal W) = _
      rw [hDW, snc_comap_inv_span_singleton, map_prod]
    · have hKW : K.ideal W = Ideal.span ((fun i => Y.presheaf.map (homOfLE hWU).op (f i)) ''
          (T : Set (Fin n))) := by
        rw [← K.map_ideal hWU, hK, Ideal.map_span, Set.image_image]
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      change Ideal.comap _ (K.ideal W) = _
      rw [hKW]
      refine (comap_hom_span_iso (g.appIso U').symm _).trans ?_
      rw [Set.image_image]
      rfl

theorem goodAt_transport {Y₁ Y : Scheme.{u}} (φ : Y₁ ⟶ Y) (V : Y.Opens) (hiso : IsIso (φ ∣_ V))
    (B₁ X₁ : Closeds Y₁) (B X : Closeds Y)
    (hB : ∀ z ∈ φ ⁻¹ᵁ V, z ∈ (B₁ : Set Y₁) ↔ φ.base z ∈ (B : Set Y))
    (hX : ∀ z ∈ φ ⁻¹ᵁ V, z ∈ (X₁ : Set Y₁) ↔ φ.base z ∈ (X : Set Y)) :
    ∀ z ∈ φ ⁻¹ᵁ V, GoodAt B₁ X₁ z ↔ GoodAt B X (φ.base z) := by
  intro z hz
  have := hiso
  let z' : (φ ⁻¹ᵁ V).toScheme := ⟨z, hz⟩
  have hcomm : ∀ x, ((φ ∣_ V) ≫ V.ι).base x = φ.base ((φ ⁻¹ᵁ V).ι.base x) := by
    intro x
    rw [morphismRestrict_ι]
    rfl
  have h2 : ((φ ∣_ V) ≫ V.ι).base z' = φ.base z := hcomm z'
  change GoodAt _ _ ((φ ⁻¹ᵁ V).ι.base z') ↔ _
  rw [← h2, goodAt_iff, goodAt_iff, ← goodIdealsAt_comap_iff, ← goodIdealsAt_comap_iff,
    snc_comap_vanishingIdeal, snc_comap_vanishingIdeal, snc_comap_vanishingIdeal, snc_comap_vanishingIdeal]
  have hpre1 : B₁.preimage (φ ⁻¹ᵁ V).ι.continuous = B.preimage ((φ ∣_ V) ≫ V.ι).continuous := by
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    rw [hcomm]
    exact hB _ x.2
  have hpre2 : X₁.preimage (φ ⁻¹ᵁ V).ι.continuous = X.preimage ((φ ∣_ V) ≫ V.ι).continuous := by
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
    rw [hcomm]
    exact hX _ x.2
  rw [hpre1, hpre2]

theorem closure_preimage_eq_preimage_closure {W M₃ M : Scheme.{u}} (p₄ : W ⟶ M₃) (π₃ : M₃ ⟶ M) (S : Set M)
    (U₃ : M₃.Opens) (hiso : IsIso (p₄ ∣_ U₃)) (hsub : closure (π₃.base ⁻¹' S) ⊆ (U₃ : Set M₃)) :
    closure ((p₄ ≫ π₃).base ⁻¹' S) = p₄.base ⁻¹' closure (π₃.base ⁻¹' S) := by
  have := hiso
  apply le_antisymm
  · refine closure_minimal ?_ (isClosed_closure.preimage p₄.base.hom.continuous)
    intro x hx
    exact subset_closure hx
  · intro w hw
    have hwU : w ∈ p₄ ⁻¹ᵁ U₃ := hsub hw
    let g : (p₄ ⁻¹ᵁ U₃).toScheme ⟶ M₃ := (p₄ ∣_ U₃) ≫ U₃.ι
    have hcomm : ∀ x, g.base x = p₄.base ((p₄ ⁻¹ᵁ U₃).ι.base x) := by
      intro x
      change ((p₄ ∣_ U₃) ≫ U₃.ι).base x = _
      rw [morphismRestrict_ι]
      rfl
    rw [mem_closure_iff]
    intro o ho hwo
    let o' : Set (p₄ ⁻¹ᵁ U₃).toScheme := (p₄ ⁻¹ᵁ U₃).ι.base ⁻¹' o
    have ho' : IsOpen o' := ho.preimage (p₄ ⁻¹ᵁ U₃).ι.base.hom.continuous
    have hgo : IsOpen (g.base '' o') := g.isOpenEmbedding.isOpenMap _ ho'
    let w' : (p₄ ⁻¹ᵁ U₃).toScheme := ⟨w, hwU⟩
    have hw' : p₄.base w ∈ g.base '' o' := ⟨w', hwo, (hcomm w').trans rfl⟩
    obtain ⟨m, ⟨x', hx'o, rfl⟩, hmS⟩ := (mem_closure_iff.mp hw) _ hgo hw'
    refine ⟨(p₄ ⁻¹ᵁ U₃).ι.base x', hx'o, ?_⟩
    change π₃.base (p₄.base _) ∈ S
    rw [← hcomm]
    exact hmS

theorem isRegularLocalRing_of_rsop {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    {x : Fin n → R} (hx : IsRegularSystemOfParameters R n x) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hx.2, ← hx.1]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range x)
  have h2 : (Set.range x).ncard ≤ n := by
    calc (Set.range x).ncard ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact_mod_cast h1.trans h2

theorem isStrictNormalCrossingsAt_of_goodAt {M : Scheme.{u}} [IsLocallyNoetherian M] {E X : Closeds M} {x : M}
    (h : GoodAt E X x) : IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal E) x := by
  obtain ⟨U, hx, n, f, S, T, -, hrsop, hE, -⟩ := h
  exact ⟨isRegularLocalRing_of_rsop hrsop, U, hx, n, f, S, hrsop, hE⟩

end Together.Embedded.Stages

namespace Together.Embedded

open Desingularization Stages

theorem embeddedAssemblyOfStages_of_sncZ
    (hZ : ∀ (M W M₃ : Scheme.{u}) (E X Z : Closeds M) (π₃ : M₃ ⟶ M) (p₄ : W ⟶ M₃) (J₄ J₄' : M₃.IdealSheafData),
      EmbeddedSetting M E X Z → IsNoetherian M₃ →
      IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π₃) →
      IsStrictLogResolution (preimageCloseds π₃ (Z ⊔ E)) J₄ p₄ → IsBlowup p₄ J₄' →
      (J₄'.support : Set M₃) ⊆ π₃.base ⁻¹' (Z : Set M) →
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₄ ≫ π₃) Z))) :
    EmbeddedAssemblyOfStages.{u} := by
  intro hSLR hBE hBC hBP M E X Z hset M₁ M₂ M₃ W a₁ p₁ a₂ p₂ a₃ p₃ p₄ J₄ J₄' h3 hslr hb₄ hJ₄'
  have hslr' := hslr
  obtain ⟨hb₁, hb₂, hb₃, ha₁, ha₂, ha₃, hiso3, hcart3, hgood3⟩ := h3
  obtain ⟨hJB, hb4J, hprop4, hregW, hsncW, hinv, U₃, hU₃, hisoU₃⟩ := hslr
  have : IsNoetherian M := hset.1.1
  have : IsProper p₁ := hBP M M₁ p₁ a₁ hb₁
  have : IsNoetherian M₁ := isNoetherian_of_isProper p₁
  have : IsProper p₂ := hBP M₁ M₂ p₂ a₂ hb₂
  have : IsNoetherian M₂ := isNoetherian_of_isProper p₂
  have : IsProper p₃ := hBP M₂ M₃ p₃ a₃ hb₃
  have : IsNoetherian M₃ := isNoetherian_of_isProper p₃
  have : IsProper p₄ := hprop4
  refine ⟨inferInstance, hregW, ?_, ?_, hZ M W M₃ E X Z _ p₄ J₄ J₄' hset inferInstance hcart3 hslr' hb₄ hJ₄', ?_⟩
  · rw [morphismRestrict_comp]
    have h4 : IsIso (p₄ ∣_ (p₃ ≫ p₂ ≫ p₁) ⁻¹ᵁ (complOpens Z)) :=
      FourChain.isIso_morphismRestrict_of_le p₄ (V := J₄'.support.compl) (fun x hx hxJ => hx (hJ₄' hxJ))
        (isIso_restrict_compl_support_of_isBlowup p₄ J₄' hb₄)
    exact IsIso.comp_isIso' h4 hiso3
  · exact hsncW
  ·
    have hsub : closure ((p₃ ≫ p₂ ≫ p₁).base ⁻¹' ((X : Set M) \ (Z : Set M))) ⊆ (U₃ : Set M₃) := by
      intro z hz
      rw [hU₃]
      exact isStrictNormalCrossingsAt_of_goodAt (hgood3 z hz)
    have hcl := closure_preimage_eq_preimage_closure p₄ (p₃ ≫ p₂ ≫ p₁) ((X : Set M) \ (Z : Set M)) U₃
      hisoU₃ hsub
    intro w hw
    have hw3 : p₄.base w ∈ closure ((p₃ ≫ p₂ ≫ p₁).base ⁻¹' ((X : Set M) \ (Z : Set M))) := by
      rw [hcl] at hw
      exact hw
    have hwU : w ∈ p₄ ⁻¹ᵁ U₃ := hsub hw3
    refine (goodAt_transport p₄ U₃ hisoU₃ _ _ (preimageCloseds (p₃ ≫ p₂ ≫ p₁) (Z ⊔ E))
      (strictTransformCloseds (p₃ ≫ p₂ ≫ p₁) X Z) (fun z _ => Iff.rfl) ?_ w hwU).mpr (hgood3 _ hw3)
    intro z _
    change z ∈ closure ((p₄ ≫ p₃ ≫ p₂ ≫ p₁).base ⁻¹' ((X : Set M) \ (Z : Set M))) ↔ _
    rw [hcl]
    rfl

theorem sncPreimageZ_of_parts (hA : CartierComapOfBlowupRegular.{u}) (hB : SncOfCartierInsideSnc.{u})
    (M W M₃ : Scheme.{u}) (E X Z : Closeds M) (π₃ : M₃ ⟶ M) (p₄ : W ⟶ M₃) (J₄ J₄' : M₃.IdealSheafData)
    (_hset : EmbeddedSetting M E X Z) (_hN : IsNoetherian M₃)
    (hcart : IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π₃))
    (hslr : IsStrictLogResolution (preimageCloseds π₃ (Z ⊔ E)) J₄ p₄) (_hb : IsBlowup p₄ J₄')
    (_hJ : (J₄'.support : Set M₃) ⊆ π₃.base ⁻¹' (Z : Set M)) :
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₄ ≫ π₃) Z)) := by
  have : IsProper p₄ := hslr.2.2.1
  have : IsNoetherian W := isNoetherian_of_isProper p₄
  have hK : IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₄ ≫ π₃)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hA M₃ W _ J₄ p₄ hcart hslr.2.1 hslr.2.2.2.1
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₄ ≫ π₃)).support =
      preimageCloseds (p₄ ≫ π₃) Z := by
    rw [Scheme.IdealSheafData.support_comap]
    ext1
    simp [preimageCloseds]
  have hsub : (((Scheme.IdealSheafData.vanishingIdeal Z).comap (p₄ ≫ π₃)).support : Set W) ⊆
      (preimageCloseds (p₄ ≫ π₃) (Z ⊔ E) : Set W) := by
    rw [hsupp]
    intro w hw
    exact Or.inl hw
  have h := hB W (preimageCloseds (p₄ ≫ π₃) (Z ⊔ E)) _ hslr.2.2.2.2.1 hK hsub
  rwa [hsupp] at h

theorem embeddedAssemblyOfStages_of_parts (hA : CartierComapOfBlowupRegular.{u})
    (hB : SncOfCartierInsideSnc.{u}) : EmbeddedAssemblyOfStages.{u} :=
  embeddedAssemblyOfStages_of_sncZ (sncPreimageZ_of_parts hA hB)

end Together.Embedded
