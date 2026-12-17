import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.RegularLocalRingDomain
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Together.Embedded.ELeaves
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.DilatationReady.Saturation
import Together.Embedded.DilatationReady.Point

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

theorem DilatationReadyAt.mono {M M₂ : Scheme.{u}} {E X Z : Closeds M} {π : M₂ ⟶ M} {k h K H : ℕ} {w : M₂}
    (hkK : k ≤ K) (hhH : h ≤ H) (hw : DilatationReadyAt E X Z π k h w) : DilatationReadyAt E X Z π K H w := by
  obtain ⟨s, hs0, hs1, hs2, hp, hI, hsk, c, d, y, t, hyt, hst, hreg, hx⟩ := hw
  refine ⟨s, hs0, hs1, hs2, hp, hI, ?_, c, d, y, t, hyt, ?_, hreg, ?_⟩
  · exact le_trans (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow s hkK))) hsk
  · intro i
    have h1 : s ^ H = s ^ (H - h) * s ^ h := by rw [← pow_add, Nat.sub_add_cancel hhH]
    rw [h1, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hst i)
  · obtain ⟨e, x, a, u, h1, h2, h3, U, hy, n, f, S, b, ι, h4, h5, h6, h7, h8, h9⟩ := hx
    refine ⟨e, x, a, u, h1, h2, h3, U, hy, n, f, S, b, ι, h4, h5, h6, fun l hl j => ?_, h8, h9⟩
    have := h7 l hl j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this.trans (Nat.mul_le_mul_right _ hhH)

theorem uniformDilatationBounds : UniformDilatationBounds.{u} := by
  intro M E X Z M₂ π hc hloc
  classical
  choose! V hwV k h hkh using hloc
  let T : Set M₂ := (strictTransformCloseds π X Z : Set M₂) ∩ π.base ⁻¹' (Z : Set M)
  have hTc : IsCompact T :=
    ((strictTransformCloseds π X Z).2.inter (Z.2.preimage π.base.hom.continuous)).isCompact
  obtain ⟨t, htT, hcover⟩ := hTc.elim_nhds_subcover (fun x => (V x : Set M₂))
    (fun x hx => (V x).isOpen.mem_nhds (hwV x hx.1 hx.2))
  refine ⟨t.sup k, t.sup h, fun w hw hwZ => ?_⟩
  obtain ⟨x, hxt, hwx⟩ := Set.mem_iUnion₂.mp (hcover ⟨hw, hwZ⟩)
  have hxT := htT x hxt
  exact (hkh x hxT.1 hxT.2 w hwx hw hwZ).mono (Finset.le_sup (f := k) hxt) (Finset.le_sup (f := h) hxt)

end Together.Embedded

namespace Together.Embedded.DilatationNear

open Desingularization Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
open Together.Embedded.DilatationStalks Together.Embedded.DilatationAlg

theorem isLocallyNoetherian_of_isClosedImmersion {Y M : Scheme.{u}} [IsLocallyNoetherian M] (j : Y ⟶ M)
    [IsClosedImmersion j] : IsLocallyNoetherian Y := by
  refine isLocallyNoetherian_of_affine_cover (S := fun U : M.affineOpens => ⟨j ⁻¹ᵁ U.1, U.2.preimage j⟩) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j.base y)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
  · intro U
    haveI : IsNoetherianRing Γ(M, U.1) := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ (j.app U.1).hom (j.app_surjective U.1 U.2)

theorem associated_of_span_eq {B : Type u} [CommRing B] [IsDomain B] {a b : B}
    (h : Ideal.span {a} = Ideal.span {b}) : Associated a b :=
  Ideal.span_singleton_eq_span_singleton.mp h

theorem eq_unit_mul_of_associated {B : Type u} [CommMonoid B] {a b : B} (h : Associated a b) :
    ∃ u : B, IsUnit u ∧ a = u * b := by
  obtain ⟨v, hv⟩ := h.symm
  exact ⟨↑v, v.isUnit, by rw [← hv, mul_comm]⟩

theorem _root_.Together.Embedded.dilatationReadyNearStrictTransform : DilatationReadyNearStrictTransform.{u} := by
  intro M E X Z hset Φ hΦX hΦZ hmin Θ X₁ Y ρ₁ J₁ ρ₂ hXS M₁ M₂ a₁ p₁ a₂ p₂ j hL w hw hwZ
  classical
  obtain ⟨hb1, hb2, hloc, hcpt, hiso, hcart, hcl, hcomm, hrange⟩ := hL
  obtain ⟨hXΘ, hΘZ, hbl1, hbl2, hJ1, hreg, hsnc, hisoX, hinvZ, hinvΦ, hmon⟩ := hXS
  haveI := hloc
  haveI := hcl
  haveI := isLocallyNoetherian_of_isClosedImmersion j
  have hφ : j ≫ (p₂ ≫ p₁) = ρ₂ ≫ ρ₁ ≫ reducedSubschemeι X := by rw [hcomm, Category.assoc]
  rw [← hφ] at hinvZ hinvΦ hmon
  haveI : ∀ y', IsRegularLocalRing (Y.presheaf.stalk y') := hreg
  haveI : ∀ y', IsDomain (Y.presheaf.stalk y') := fun y' => isDomain_of_isRegularLocalRing _
  haveI : ∀ x', IsRegularLocalRing (M.presheaf.stalk x') := hset.2.1
  haveI : ∀ x', IsDomain (M.presheaf.stalk x') := fun x' => isDomain_of_isRegularLocalRing _
  obtain ⟨y, rfl⟩ : w ∈ Set.range j.base := hrange ▸ hw
  have hyZ : (j ≫ (p₂ ≫ p₁)).base y ∈ (Z : Set M) := hwZ

  obtain ⟨U₂, s₂, hyU₂, hs₂, hσ⟩ := hcart (j.base y)
  obtain ⟨k, hk⟩ := DilatationReady.exists_pow_mul_le (p₂ ≫ p₁) X Z hiso U₂ s₂ hσ

  obtain ⟨e₀, x₀, a₀, h₀, hx₀, hσa₀, hΦh₀, U₀, hU₀, n₀, f₀, S₀, b₀, ι₀, hf₀, hE₀, hrel₀, hb₀, hιa₀, hιinj₀⟩ :=
    hmon y hyZ

  obtain ⟨_, ⟨W, hWaff, rfl⟩, hyW, hWle⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ j ⁻¹ᵁ U₂.1 ⊓ (j ≫ (p₂ ≫ p₁)) ⁻¹ᵁ U₀.1 from ⟨hyU₂, hU₀⟩)
      (j ⁻¹ᵁ U₂.1 ⊓ (j ≫ (p₂ ≫ p₁)) ⁻¹ᵁ U₀.1).isOpen
  set W' : Y.affineOpens := ⟨W, hWaff⟩
  have hWU₂ : W ≤ j ⁻¹ᵁ U₂.1 := fun z hz => (hWle hz).1
  have hWU₀ : W ≤ (j ≫ (p₂ ≫ p₁)) ⁻¹ᵁ U₀.1 := fun z hz => (hWle hz).2
  set SW := j.appLE U₂.1 W hWU₂ s₂ with hSWdef
  have hσW : ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ (p₂ ≫ p₁))).ideal W' = Ideal.span {SW} := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ j U₂ W' hWU₂, hσ,
      Ideal.map_span, Set.image_singleton]
  have hσY : ∀ y' (hy' : y' ∈ W), idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ (p₂ ≫ p₁))) y' =
      Ideal.span {Y.presheaf.germ W y' hy' SW} := by
    intro y' hy'
    rw [Together.Embedded.idealAt_eq_map_germ _ W' y' hy', hσW, Ideal.map_span, Set.image_singleton]

  have hSWmem : Y.presheaf.germ W y hyW (SW ^ h₀) ∈ idealAt (Φ.comap (j ≫ (p₂ ≫ p₁))) y := by
    apply hΦh₀
    rw [hσY y hyW, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) h₀
  obtain ⟨e₁, hye₁, hsp₁⟩ := germ_mem_idealAt_spread (Φ.comap (j ≫ (p₂ ≫ p₁))) W' y hyW (SW ^ h₀) hSWmem

  have hτgerm : ∀ y' (hy' : y' ∈ W) (m : Fin n₀), Y.presheaf.germ W y' hy' ((j ≫ (p₂ ≫ p₁)).appLE U₀.1 W hWU₀ (f₀ m)) =
      ((j ≫ (p₂ ≫ p₁)).stalkMap y').hom (M.presheaf.germ U₀.1 ((j ≫ (p₂ ≫ p₁)).base y') (hWU₀ hy') (f₀ m)) :=
    fun y' hy' m => (germ_stalkMap_appLE_apply (j ≫ (p₂ ≫ p₁)) U₀.1 W hWU₀ y' hy' (hWU₀ hy') (f₀ m)).symm
  have hspread : ∀ m ∈ S₀, ∃ e : Γ(Y, W), y ∈ Y.basicOpen e ∧ ∀ (y' : Y) (hy' : y' ∈ W), y' ∈ Y.basicOpen e →
      ∀ (n : ℕ) (g : Y.presheaf.stalk y'), g * Y.presheaf.germ W y' hy' SW ^ n ∈
          Ideal.span {Y.presheaf.germ W y' hy' ((j ≫ (p₂ ≫ p₁)).appLE U₀.1 W hWU₀ (f₀ m))} →
        Y.presheaf.germ W y' hy' SW ^ h₀ * g ∈
          Ideal.span {Y.presheaf.germ W y' hy' ((j ≫ (p₂ ≫ p₁)).appLE U₀.1 W hWU₀ (f₀ m))} := by
    intro m hm
    apply germ_sat_spread W' y hyW _ SW h₀
    obtain ⟨u, hu, hsu⟩ := eq_unit_mul_of_associated (associated_of_span_eq ((hσY y hyW).symm.trans hσa₀))
    obtain ⟨v, hv, hvrel⟩ := hrel₀ m hm
    refine sat_of_monomial x₀ (prime_of_isRegularSystemOfParameters hx₀) (fun i i' hii' hdvd =>
      not_mem_span_singleton_of_isRegularSystemOfParameters hx₀ (Ne.symm hii')
        (Ideal.mem_span_singleton.mpr hdvd)) a₀ (b₀ m) h₀ (hb₀ m hm) (ι₀ m)
      (fun i hi => hιa₀ m hm i hi) _ _ u v hu hv hsu ?_
    rw [hτgerm y hyW m]
    exact hvrel
  choose! em hyem hem using hspread

  set Wo : Set Y := (Y.basicOpen e₁ : Set Y) ∩ ⋂ m ∈ S₀, (Y.basicOpen (em m) : Set Y) with hWodef
  have hWoopen : IsOpen Wo :=
    (Y.basicOpen e₁).isOpen.inter (isOpen_biInter_finset fun m _ => (Y.basicOpen (em m)).isOpen)
  have hyWo : y ∈ Wo := ⟨hye₁, Set.mem_iInter₂.mpr fun m hm => hyem m hm⟩
  have hWoW : Wo ⊆ W := fun z hz => Y.basicOpen_le e₁ hz.1
  obtain ⟨V₀, hV₀open, hV₀⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp hWoopen
  refine ⟨⟨V₀ ∩ U₂.1, hV₀open.inter U₂.1.isOpen⟩, ⟨(hV₀ ▸ hyWo : y ∈ j.base ⁻¹' V₀), hyU₂⟩, k, h₀,
    fun w' hw'V hw'ST hw'Z => ?_⟩
  obtain ⟨y', rfl⟩ : w' ∈ Set.range j.base := hrange ▸ hw'ST
  have hy'Wo : y' ∈ Wo := hV₀ ▸ (hw'V.1 : j.base y' ∈ V₀)
  have hy'W : y' ∈ W := hWoW hy'Wo
  have hy'Z : (j ≫ (p₂ ≫ p₁)).base y' ∈ (Z : Set M) := hw'Z
  refine DilatationPoint.dilatationReadyAt_of_point hset hmin (p₂ ≫ p₁) j hiso hrange hreg hinvZ hinvΦ hmon y' hy'Z
    k h₀ U₂ hw'V.2 s₂ hs₂ hσ hk ?_ ?_
  · rw [hσY y' hy'W, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
    exact hsp₁ y' hy'W hy'Wo.1
  · intro e x a h' U hU n f S b ι hx hσa hf hE hrel hble
    have hφU₀ : (j ≫ (p₂ ≫ p₁)).base y' ∈ U₀.1 := hWU₀ hy'W
    have hassoc : Associated (∏ m ∈ S₀, M.presheaf.germ U₀.1 _ hφU₀ (f₀ m))
        (∏ l ∈ S, M.presheaf.germ U.1 _ hU (f l)) := by
      have h1 : idealAt (Scheme.IdealSheafData.vanishingIdeal E) ((j ≫ (p₂ ≫ p₁)).base y') =
          Ideal.span {∏ m ∈ S₀, M.presheaf.germ U₀.1 _ hφU₀ (f₀ m)} := by
        rw [Together.Embedded.idealAt_eq_map_germ _ U₀ _ hφU₀, hE₀, Ideal.map_span, Set.image_singleton, map_prod]
      have h2 : idealAt (Scheme.IdealSheafData.vanishingIdeal E) ((j ≫ (p₂ ≫ p₁)).base y') =
          Ideal.span {∏ l ∈ S, M.presheaf.germ U.1 _ hU (f l)} := by
        rw [Together.Embedded.idealAt_eq_map_germ _ U _ hU, hE, Ideal.map_span, Set.image_singleton, map_prod]
      exact associated_of_span_eq (h1.symm.trans h2)
    obtain ⟨u, hu, hsu⟩ := eq_unit_mul_of_associated (associated_of_span_eq ((hσY y' hy'W).symm.trans hσa))
    refine le_of_sat_compare ((j ≫ (p₂ ≫ p₁)).stalkMap y').hom S₀ (fun m => M.presheaf.germ U₀.1 _ hφU₀ (f₀ m))
      (fun l => M.presheaf.germ U.1 _ hU (f l)) hf S hassoc x hx a _ u hu hsu b ι h' hble hrel h₀ ?_
    intro m hm n g hg
    have := hem m hm y' hy'W (Set.mem_iInter₂.mp hy'Wo.2 m hm) n g
    rw [hτgerm y' hy'W m] at this
    exact this hg

end Together.Embedded.DilatationNear
