import Desingularization.FunctorialResolution.IntegralClosurePowers.DivisibilityOnBlowupCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem exists_isAffineOpen_le {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  exact ⟨V, hV, hxV, hVW⟩

theorem false_of_span_mem_nonZeroDivisors {R H : Type u} [CommRing R] [CommRing H] (ψ : R →+* H) (Q : Ideal H) (hQ : Q ≠ ⊤)
    (G : Set R) (c : R) (hc : c ∈ Ideal.span G) (hγ : ψ c ∈ nonZeroDivisors H)
    (hG : ∀ g ∈ G, ∃ u ∈ Q, ψ g = u * ψ c) : False := by
  have key : ∀ x ∈ Ideal.span G, ∃ q ∈ Q, ψ x = q * ψ c := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hG x hx
    | zero => exact ⟨0, Q.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq, hqy⟩ := hy
      exact ⟨p + q, Q.add_mem hp hq, by rw [map_add, hpx, hqy, add_mul]⟩
    | smul r x _ hx =>
      obtain ⟨q, hq, hqx⟩ := hx
      exact ⟨ψ r * q, Q.mul_mem_left _ hq, by rw [smul_eq_mul, map_mul, hqx, mul_assoc]⟩
  obtain ⟨q, hq, hcq⟩ := key c hc
  have h0 : (1 - q) * ψ c = 0 := by rw [sub_mul, one_mul, ← hcq, sub_self]
  have h1 : 1 = q := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hγ).2 _ h0)
  exact hQ ((Ideal.eq_top_iff_one Q).mpr (h1 ▸ hq))

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  {ιY : Desingularization.Blowup.affineBlowup I ⟶ B} [IsOpenImmersion ιY]

theorem blowupChart_le_preimage (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (V : (Desingularization.Blowup.affineBlowup I).Opens) :
    ιY ''ᵁ V ≤ b ⁻¹ᵁ U := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := hx
  have hy : ιY.base y ∈ Set.range ιY.base := ⟨y, rfl⟩
  rw [hrange] at hy
  exact hy

theorem blowupChart_isAffineOpen (c : ↥I) : IsAffineOpen (ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) := by
  exact ((isAffineOpen_top _).image_of_isOpenImmersion _).image_of_isOpenImmersion _

variable (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec)
include hcomm

theorem blowupChart_basicOpen_le (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (a : Γ(S, U)) (ha : a ∈ I) :
    B.basicOpen (b.app U a) ≤ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  intro x hx
  have hxU : x ∈ b ⁻¹ᵁ U := B.basicOpen_le _ hx
  obtain ⟨y, rfl⟩ : x ∈ Set.range ιY.base := by rw [hrange]; exact hxU
  rw [Scheme.Hom.apply_mem_image_iff, Scheme.Hom.image_top_eq_opensRange]
  let f₀ := (AffineBlowup.toSpec I).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of Γ(S, U))).inv a)
  have hyW : y ∈ (affineBlowup I).basicOpen f₀ := by
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_of_affine]
    have h1 : ιY.base y ∈ b ⁻¹ᵁ S.basicOpen a := by rw [Scheme.preimage_basicOpen]; exact hx
    have h2 : (ιY ≫ b).base y ∈ S.basicOpen a := h1
    rw [hcomm] at h2
    have h3 : (AffineBlowup.toSpec I).base y ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a := h2
    rw [hU.fromSpec_preimage_basicOpen] at h3
    exact h3
  obtain ⟨V, hVaff, hyV, hVW⟩ := exists_isAffineOpen_le y _ hyW
  have hcart : IsLocallyGeneratedByNonZeroDivisor
      ((specIdealSheaf I).comap (𝟙 (affineBlowup I) ≫ AffineBlowup.toSpec I)) := by
    rw [Category.id_comp]; exact isLocallyGeneratedByNonZeroDivisor_comap_toSpec I
  have hunit : IsUnit (sectionsRingHom (𝟙 (affineBlowup I) ≫ AffineBlowup.toSpec I) V a) := by
    have hu : IsUnit ((affineBlowup I).presheaf.map
        (homOfLE ((affineBlowup I).basicOpen_le f₀)).op f₀) :=
      RingedSpace.isUnit_res_basicOpen (affineBlowup I).toRingedSpace f₀
    have hu' := hu.map ((affineBlowup I).presheaf.map (homOfLE hVW).op).hom
    rw [← CommRingCat.comp_apply, ← Functor.map_comp] at hu'
    rw [Category.id_comp, sectionsRingHom_apply, Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact hu'
  refine mem_opensRange_affineBlowupChart_of_ideal_eq_span I (𝟙 _) hcart y ⟨a, ha⟩
    ⟨⟨V, hVaff⟩, hyV, ?_⟩
  rw [comap_specIdealSheaf_ideal, Ideal.span_singleton_eq_top.mpr hunit]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hunit

omit hcomm in
theorem blowupChart_exists_mem (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (G : Set Γ(S, U))
    (hG : Ideal.span G = I) (x : B) (hx : x ∈ b ⁻¹ᵁ U) :
    ∃ a ∈ G, ∃ ha : a ∈ I, x ∈ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range ιY.base := by rw [hrange]; exact hx
  have hy : y ∈ (⨆ c : I, Proj.basicOpen (reesGrading I) (reesGenerator I c)) := by
    rw [iSup_proj_basicOpen_reesGenerator_eq_top]; trivial
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  by_contra hne
  push Not at hne
  have hG' : ∀ g ∈ G, ∀ hg : g ∈ I, reesGenerator I ⟨g, hg⟩ ∈ y.asHomogeneousIdeal := by
    intro g hg hgI
    have := hne g hg hgI
    rw [Scheme.Hom.apply_mem_image_iff, Scheme.Hom.image_top_eq_opensRange,
      opensRange_affineBlowupChart_eq_basicOpen] at this
    exact not_not.mp fun h => this ((Proj.mem_basicOpen _ _ _).mpr h)
  have key : ∀ z ∈ Ideal.span G, ∀ hz : z ∈ I, reesGenerator I ⟨z, hz⟩ ∈ y.asHomogeneousIdeal := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hG' z hz
    | zero =>
      intro h0
      have : reesGenerator I ⟨0, h0⟩ = 0 := by ext1; simp [reesGenerator]
      rw [this]; exact zero_mem _
    | add z w hz hw ihz ihw =>
      intro hzw
      have : reesGenerator I ⟨z + w, hzw⟩ = reesGenerator I ⟨z, hG ▸ hz⟩ + reesGenerator I ⟨w, hG ▸ hw⟩ := by
        ext1; simp [reesGenerator]
      rw [this]; exact add_mem (ihz _) (ihw _)
    | smul r z hz ihz =>
      intro hrz
      have : reesGenerator I ⟨r • z, hrz⟩ = algebraMap Γ(S, U) (reesAlgebra I) r * reesGenerator I ⟨z, hG ▸ hz⟩ := by
        ext1; simp [reesGenerator, Polynomial.C_mul_monomial]
      rw [this]; exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _ (ihz _)
  exact (Proj.mem_basicOpen _ _ _).mp hc (key c (hG ▸ c.2) c.2)

end Desingularization.FunctorialResolution.IntegralClosurePowers
