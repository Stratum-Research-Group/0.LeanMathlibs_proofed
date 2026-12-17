import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.ChartNonZeroDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem exists_isAffineOpen_mem_le {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ W := by
  obtain ⟨v, hv, hxv, hvW⟩ := (X.isBasis_affineOpens).exists_subset_of_mem_open
    (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, hVmem, rfl⟩ := hv
  exact ⟨V, hVmem, hxv, SetLike.coe_subset_coe.mp hvW⟩

theorem false_of_forall_apply_eq_mul_of_ne_top {R H : Type u} [CommRing R] [CommRing H] (ψ : R →+* H) (Q : Ideal H) (hQ : Q ≠ ⊤)
    (G : Set R) (c : R) (hc : c ∈ Ideal.span G) (hγ : ψ c ∈ nonZeroDivisors H)
    (hG : ∀ g ∈ G, ∃ u ∈ Q, ψ g = u * ψ c) : False := by
  have hP : ∀ k ∈ Ideal.span G, ∃ u ∈ Q, ψ k = u * ψ c := by
    intro k hk
    induction hk using Submodule.span_induction with
    | mem k hk => exact hG k hk
    | zero => exact ⟨0, Q.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, e⟩ := hx
      obtain ⟨v, hv, f⟩ := hy
      exact ⟨u + v, Q.add_mem hu hv, by rw [map_add, e, f, add_mul]⟩
    | smul r x _ hx =>
      obtain ⟨u, hu, e⟩ := hx
      exact ⟨ψ r * u, Q.mul_mem_left _ hu, by rw [smul_eq_mul, map_mul, e, mul_assoc]⟩
  obtain ⟨u, hu, e⟩ := hP c hc
  have h0 : (1 - u) * ψ c = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  have h1 := (mem_nonZeroDivisors_iff_right.mp hγ) _ h0
  rw [sub_eq_zero] at h1
  exact hQ ((Ideal.eq_top_iff_one _).mpr (h1 ▸ hu))

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  {ιY : Desingularization.Blowup.affineBlowup I ⟶ B} [IsOpenImmersion ιY]

theorem image_le_preimage_of_range_eq (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (V : (Desingularization.Blowup.affineBlowup I).Opens) :
    ιY ''ᵁ V ≤ b ⁻¹ᵁ U := by
  rintro x ⟨y, -, rfl⟩
  show ιY.base y ∈ (b ⁻¹ᵁ U : Set B)
  rw [← hrange]
  exact ⟨y, rfl⟩

theorem isAffineOpen_image_chart (c : ↥I) : IsAffineOpen (ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) :=
  ((isAffineOpen_top _).image_of_isOpenImmersion (Desingularization.Blowup.affineBlowupChart I c)).image_of_isOpenImmersion ιY

variable (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec)
include hcomm

theorem basicOpen_app_le_image_chart (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (a : Γ(S, U)) (ha : a ∈ I) :
    B.basicOpen (b.app U a) ≤ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  intro x hx
  have hxU : x ∈ (b ⁻¹ᵁ U : Set B) := B.basicOpen_le _ hx
  rw [← hrange] at hxU
  obtain ⟨y, rfl⟩ := hxU
  have hx2 : ιY.base y ∈ b ⁻¹ᵁ S.basicOpen a := by
    rw [Scheme.preimage_basicOpen]; exact hx
  have hyU : y ∈ (ιY ≫ b) ⁻¹ᵁ U := B.basicOpen_le _ hx
  have hy0 : y ∈ (Desingularization.Blowup.affineBlowup I).basicOpen ((ιY ≫ b).appLE U ((ιY ≫ b) ⁻¹ᵁ U) le_rfl a) := by
    rw [Scheme.basicOpen_appLE]; exact ⟨hyU, hx2⟩
  have hy : y ∈ (Desingularization.Blowup.affineBlowup I).basicOpen
      (Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) ((ιY ≫ b) ⁻¹ᵁ U) a) := by
    rw [← appLE_eq_sectionsRingHom_of_eq_comp hU _ hcomm _ le_rfl a]; exact hy0
  obtain ⟨W, hWaff, hyW, hWle⟩ := exists_isAffineOpen_mem_le y _ hy
  have hW0 : W ≤ (ιY ≫ b) ⁻¹ᵁ U := hWle.trans ((Desingularization.Blowup.affineBlowup I).basicOpen_le _)
  have hunit : IsUnit (Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) W a) := by
    rw [Desingularization.Blowup.sectionsRingHom_restrict _ hW0]
    have hu := (Desingularization.Blowup.affineBlowup I).toRingedSpace.isUnit_res_basicOpen
      (Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) ((ιY ≫ b) ⁻¹ᵁ U) a)
    have e3 : ((Desingularization.Blowup.affineBlowup I).presheaf.map (homOfLE hW0).op).hom
        (Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) ((ιY ≫ b) ⁻¹ᵁ U) a) =
        ((Desingularization.Blowup.affineBlowup I).presheaf.map (homOfLE hWle).op).hom
          (((Desingularization.Blowup.affineBlowup I).presheaf.map (homOfLE ((Desingularization.Blowup.affineBlowup I).basicOpen_le _)).op).hom
            (Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) ((ιY ≫ b) ⁻¹ᵁ U) a)) := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [e3]
    exact hu.map _
  have hcart : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf I).comap (𝟙 (Desingularization.Blowup.affineBlowup I) ≫ Desingularization.Blowup.AffineBlowup.toSpec I)) := by
    rw [Category.id_comp]; exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_comap_toSpec I
  have hideal : ((Desingularization.Blowup.specIdealSheaf I).comap (𝟙 (Desingularization.Blowup.affineBlowup I) ≫ Desingularization.Blowup.AffineBlowup.toSpec I)).ideal ⟨W, hWaff⟩ =
      Ideal.span {(Desingularization.Blowup.sectionsRingHom (𝟙 (Desingularization.Blowup.affineBlowup I) ≫ Desingularization.Blowup.AffineBlowup.toSpec I) W
        ((⟨a, ha⟩ : ↥I) : Γ(S, U)))} := by
    rw [Category.id_comp, Desingularization.Blowup.comap_specIdealSheaf_ideal]
    rw [Ideal.span_singleton_eq_top.mpr hunit]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hunit
  have hmem := Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span I (𝟙 _) hcart y ⟨a, ha⟩
    ⟨⟨W, hWaff⟩, hyW, hideal⟩
  refine ⟨y, ?_, rfl⟩
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact hmem

omit hcomm in
theorem exists_mem_image_chart_of_span_eq (hrange : Set.range ιY.base = (b ⁻¹ᵁ U : Set B)) (G : Set Γ(S, U))
    (hG : Ideal.span G = I) (x : B) (hx : x ∈ b ⁻¹ᵁ U) :
    ∃ a ∈ G, ∃ ha : a ∈ I, x ∈ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  have hx' : x ∈ (b ⁻¹ᵁ U : Set B) := hx
  rw [← hrange] at hx'
  obtain ⟨y, rfl⟩ := hx'
  obtain ⟨c, q, hq⟩ := exists_mem_opensRange_affineBlowupChart I y
  by_contra hcon
  have hG' : ∀ a ∈ G, ∃ u ∈ (q.asIdeal : Ideal (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))),
      Desingularization.Blowup.chartRingHom I c a = u * Desingularization.Blowup.chartRingHom I c (c : Γ(S, U)) := by
    intro a haG
    have ha : a ∈ I := hG ▸ Ideal.subset_span haG
    refine ⟨Desingularization.Blowup.chartFraction I c ⟨a, ha⟩, ?_, Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul I c ⟨a, ha⟩⟩
    by_contra hn
    apply hcon
    have := mem_opensRange_affineBlowupChart_of_chartFraction_not_mem I c ⟨a, ha⟩ q hn
    rw [hq] at this
    refine ⟨a, haG, ha, y, ?_, rfl⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact this
  exact false_of_forall_apply_eq_mul_of_ne_top (Desingularization.Blowup.chartRingHom I c) _ q.isPrime.ne_top G (c : Γ(S, U)) (by rw [hG]; exact c.2)
    (Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c) hG'

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
