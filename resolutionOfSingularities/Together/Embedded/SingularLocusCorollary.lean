import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.GoodPoints
import Together.Embedded.RegularQuotient
import Together.Embedded.PLeaves.Snc
import Together.Embedded.ELeaves
import Together.Embedded.StatementCorollaries

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.SingularLocusCorollary

open Desingularization IsLocalRing Together.Embedded.GoodPoints

theorem exists_mul_mem_of_map_le {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime]
    (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L p] (J1 J2 : Ideal A) (h1 : J1.FG)
    (h : J1.map (algebraMap A L) ≤ J2.map (algebraMap A L)) :
    ∃ t ∉ p, ∀ a ∈ J1, t * a ∈ J2 := by
  classical
  obtain ⟨G, hG⟩ := h1
  have hg : ∀ g ∈ G, ∃ s ∈ p.primeCompl, s * g ∈ J2 := by
    intro g hg
    have hg' : algebraMap A L g ∈ J2.map (algebraMap A L) :=
      h (Ideal.mem_map_of_mem _ (hG ▸ Submodule.subset_span hg))
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := p.primeCompl) (S := L) _ g).mp hg'
  choose! s hsp hs using hg
  refine ⟨∏ g ∈ G, s g, ?_, ?_⟩
  · show ∏ g ∈ G, s g ∈ p.primeCompl
    exact p.primeCompl.prod_mem fun g hg => hsp g hg
  · intro a ha
    rw [← hG] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rw [← Finset.mul_prod_erase G s hx, mul_comm (s x), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hs x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx

theorem exists_affine_sections_germ_eq {M : Scheme.{u}} {x : M} (U₀ : M.Opens) (hx : x ∈ U₀) {n : ℕ}
    (y : Fin n → M.presheaf.stalk x) :
    ∃ (W : M.affineOpens) (hxW : x ∈ W.1), W.1 ≤ U₀ ∧
      ∃ f : Fin n → Γ(M, W.1), ∀ j, M.presheaf.germ W.1 x hxW (f j) = y j := by
  choose V hxV s hs using fun j => TopCat.Presheaf.exists_germ_eq M.presheaf (y j)
  have hopen : IsOpen ((U₀ : Set M) ∩ ⋂ j, (V j : Set M)) :=
    U₀.2.inter (isOpen_iInter_of_finite fun j => (V j).2)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWsub⟩ := M.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (U₀ : Set M) ∩ ⋂ j, (V j : Set M) from ⟨hx, Set.mem_iInter.mpr hxV⟩) hopen
  have hWV : ∀ j, W ≤ V j := fun j z hz => Set.mem_iInter.mp (hWsub hz).2 j
  refine ⟨⟨W, hW⟩, hxW, fun z hz => (hWsub hz).1, fun j => M.presheaf.map (homOfLE (hWV j)).op (s j), ?_⟩
  intro j
  rw [M.presheaf.germ_res_apply]
  exact hs j

theorem goodAt_bot_of_isRegularLocalRing (hRQ : RegularQuotientIdealIsParameterPart.{u}) {M : Scheme.{u}}
    [IsLocallyNoetherian M] {X : Closeds M} (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    (hMreg : IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)))
    (hzreg : IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z)) :
    GoodAt ⊥ X ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) := by
  classical
  set x := (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z with hxdef
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, -⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ

  set K := ((Scheme.IdealSheafData.vanishingIdeal X).ideal ⟨U₀, hU₀⟩).map (M.presheaf.germ U₀ x hxU₀).hom
    with hK
  have hker : RingHom.ker ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι.stalkMap z).hom = K :=
    ker_stalkMap_subschemeι z ⟨U₀, hU₀⟩ hxU₀
  have hsurj : Function.Surjective ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι.stalkMap z).hom :=
    (Scheme.IdealSheafData.vanishingIdeal X).subschemeι.stalkMap_surjective z
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hregK : IsRegularLocalRing (M.presheaf.stalk x ⧸ K) := IsRegularLocalRing.of_ringEquiv e.symm
  have hKtop : K ≠ ⊤ := by
    intro htop
    have : Subsingleton (M.presheaf.stalk x ⧸ K) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (hregK.toIsLocalRing.toNontrivial).exists_pair_ne.elim fun a ha => ha.elim fun b hab =>
      hab (Subsingleton.elim a b)
  obtain ⟨c, m, y, hy, hKy⟩ := hRQ (M.presheaf.stalk x) K hKtop hMreg hregK

  obtain ⟨W, hxW, hWU₀, f, hf⟩ := exists_affine_sections_germ_eq U₀ hxU₀ y
  have hfy : (fun j => M.presheaf.germ W.1 x hxW (f j)) = y := funext hf
  let T : Finset (Fin (c + m)) := Finset.univ.map (Fin.castAddEmb m)
  have hKW : ((Scheme.IdealSheafData.vanishingIdeal X).ideal W).map (M.presheaf.germ W.1 x hxW).hom =
      (Ideal.span (f '' (T : Set (Fin (c + m))))).map (M.presheaf.germ W.1 x hxW).hom := by
    rw [map_germ_ideal_eq _ W ⟨U₀, hU₀⟩ hxW hxU₀, ← hK, hKy, Ideal.map_span, ← Set.image_comp]
    congr 1
    ext b
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castAdd m i, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩),
        (hf _)⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hk)
      exact ⟨i, (hf _).symm⟩

  have : IsNoetherianRing Γ(M, W.1) := IsLocallyNoetherian.component_noetherian W
  let := M.presheaf.algebra_section_stalk (⟨x, hxW⟩ : W.1)
  have hloc := W.2.isLocalization_stalk ⟨x, hxW⟩
  obtain ⟨t₁, ht₁p, ht₁⟩ := exists_mul_mem_of_map_le (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal
    (M.presheaf.stalk x) _ _ (IsNoetherian.noetherian _) hKW.le
  obtain ⟨t₂, ht₂p, ht₂⟩ := exists_mul_mem_of_map_le (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal
    (M.presheaf.stalk x) _ _ (IsNoetherian.noetherian _) hKW.ge
  have hxg : x ∈ M.basicOpen (t₁ * t₂) := by
    rw [Scheme.mem_basicOpen _ _ x hxW]
    exact IsLocalization.map_units (M.presheaf.stalk x)
      (⟨t₁ * t₂, (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl.mul_mem ht₁p ht₂p⟩ :
        (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl)
  have hlocD := W.2.isLocalization_basicOpen (t₁ * t₂)
  have hu₁ : IsUnit (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂)) t₁) := by
    apply isUnit_of_mul_isUnit_left (y := algebraMap _ _ t₂)
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (t₁ * t₂)
  have hu₂ : IsUnit (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂)) t₂) := by
    apply isUnit_of_mul_isUnit_right (x := algebraMap _ _ t₁)
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (t₁ * t₂)
  have hmapeq : ((Scheme.IdealSheafData.vanishingIdeal X).ideal W).map
        (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂))) =
      (Ideal.span (f '' (T : Set (Fin (c + m))))).map (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂))) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap]
      have h1 := Ideal.mem_map_of_mem (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂))) (ht₁ a ha)
      rw [map_mul] at h1
      obtain ⟨u, hu⟩ := hu₁
      have h2 := Ideal.mul_mem_left _ (↑u⁻¹) h1
      rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap]
      have h1 := Ideal.mem_map_of_mem (algebraMap Γ(M, W.1) Γ(M, M.basicOpen (t₁ * t₂))) (ht₂ a ha)
      rw [map_mul] at h1
      obtain ⟨u, hu⟩ := hu₂
      have h2 := Ideal.mul_mem_left _ (↑u⁻¹) h1
      rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2

  have hbot : Scheme.IdealSheafData.vanishingIdeal (⊥ : Closeds M) = ⊤ :=
    top_le_iff.mp (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp bot_le)
  let U' : M.affineOpens := ⟨M.basicOpen (t₁ * t₂), W.2.basicOpen (t₁ * t₂)⟩
  let f' : Fin (c + m) → Γ(M, M.basicOpen (t₁ * t₂)) :=
    fun j => (M.presheaf.map (homOfLE (M.basicOpen_le (t₁ * t₂))).op).hom (f j)
  refine ⟨U', hxg, c + m, f', ∅, T, Finset.disjoint_empty_left T, ?_, ?_, ?_⟩
  · convert hy using 2 with j
    simp only [f']
    rw [M.presheaf.germ_res_apply]
    exact hf j
  · rw [hbot, Finset.prod_empty, Ideal.span_singleton_one]
    rfl
  · change (Scheme.IdealSheafData.vanishingIdeal X).ideal (M.affineBasicOpen (t₁ * t₂)) = _
    rw [← (Scheme.IdealSheafData.vanishingIdeal X).map_ideal_basicOpen W (t₁ * t₂)]
    refine hmapeq.trans ?_
    rw [Ideal.map_span, ← Set.image_comp]
    rfl

theorem embeddedResolutionSingularLocusOfSequenceForm_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K)
    (hSC : SingularLocusClosedTheorem.{u}) : EmbeddedResolutionSingularLocusOfSequenceForm.{u} := by
  intro hRQ hE k _ _ M p _ _ hM X
  classical

  have hK : ∀ (q : ℕ) [Fact q.Prime] [CharP k q], (frobenius k q).Finite :=
    fun q _ _ => RingHom.Finite.of_surjective _ (PerfectRing.bijective_frobenius (R := k) (p := q)).2
  have hFk : ∀ x : Spec (CommRingCat.of k), HasFFiniteResidueFieldAt _ x :=
    hasFFiniteResidueFieldAt_spec_field k hK
  have hFkr : HasFFiniteResidueFields k := hasFFiniteResidueFields_of_spec k hFk
  have hqef : ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] [QuasiCompact q],
      QEF Y := fun Y q _ _ =>
    ⟨isNoetherian_of_lft q, isQuasiExcellent_of_lft hFT (hPF k) hFkr q,
      hasFFiniteResidueFieldAt_of_lft hG hFF q hFk⟩
  have hqM : QEF M := hqef M p
  have : IsNoetherian M := hqM.1

  set ι := (Scheme.IdealSheafData.vanishingIdeal X).subschemeι with hι
  have hqX : QEF (Scheme.IdealSheafData.vanishingIdeal X).subscheme := hqef _ (ι ≫ p)
  have : IsNoetherian (Scheme.IdealSheafData.vanishingIdeal X).subscheme := hqX.1
  have hSing : IsClosed (singularLocus (Scheme.IdealSheafData.vanishingIdeal X).subscheme) := hSC _ hqX.2.1
  have hrange : Set.range ι.base = (X : Set M) := by
    rw [hι, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let Z : Closeds M := ⟨ι.base '' singularLocus (Scheme.IdealSheafData.vanishingIdeal X).subscheme,
    ι.isClosedEmbedding.isClosedMap _ hSing⟩
  refine ⟨Z, rfl, ?_⟩
  apply hE M hqM hM ⊥ X Z
  · intro y
    exact isStrictNormalCrossingsAt_vanishingIdeal_of_not_mem ⊥ y (by simp) (hM y)
  · rintro _ ⟨z, -, rfl⟩
    rw [← hrange]
    exact ⟨z, rfl⟩
  · intro x hx
    rw [← hrange] at hx
    obtain ⟨z, rfl⟩ := hx
    have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal M X
    have hint := interior_singularLocus_eq_empty (Scheme.IdealSheafData.vanishingIdeal X).subscheme
    have hz : z ∈ closure (singularLocus (Scheme.IdealSheafData.vanishingIdeal X).subscheme)ᶜ := by
      rw [closure_compl, hint]
      simp
    refine closure_mono ?_ (image_closure_subset_closure_image ι.continuous ⟨z, hz, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hrange ▸ ⟨w, rfl⟩, ?_⟩
    rintro ⟨w', hw', hww'⟩
    exact hw (ι.isClosedEmbedding.injective hww' ▸ hw')
  · intro x hx hxZ
    rw [← hrange] at hx
    obtain ⟨z, rfl⟩ := hx
    have hzreg : IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z) := by
      by_contra hcon
      exact hxZ ⟨z, hcon, rfl⟩
    exact goodAt_bot_of_isRegularLocalRing hRQ z (hM _) hzreg

theorem embeddedResolutionOffSingularLocus_iff :
    EmbeddedResolutionOffSingularLocus.{u} ↔ EmbeddedResolutionSingularLocusPerfectField.{u} :=
  Iff.rfl

theorem embeddedResolutionOffSingularLocus_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K)
    (hSC : SingularLocusClosedTheorem.{u}) (hRQ : RegularQuotientIdealIsParameterPart.{u})
    (hE : EmbeddedResolutionBySequenceTheorem.{u}) : EmbeddedResolutionOffSingularLocus.{u} :=
  embeddedResolutionOffSingularLocus_iff.mpr
    (embeddedResolutionSingularLocusOfSequenceForm_of hFT hG hFF hPF hSC hRQ hE)

end Together.Embedded.SingularLocusCorollary
