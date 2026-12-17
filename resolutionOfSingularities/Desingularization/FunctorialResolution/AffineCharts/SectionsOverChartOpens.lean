import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.FractionRingToBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

variable {A : Type u} [CommRing A]

theorem sections_fractionRing_top_eq (r : A) : Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ r =
    (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom (algebraMap A (FractionRing A) r) := by
  rw [specSectionHom_specFractionRingMap]
  simp

theorem sections_fractionRing_eq (W : (specFractionRing A).Opens) (r : A) : Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) W r =
    ((specFractionRing A).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom (algebraMap A (FractionRing A) r)) := by
  exact specSectionHom_specFractionRingMap W r

theorem sections_fractionRing_isUnit (W : (specFractionRing A).Opens) {s : A} (hs : s ∈ nonZeroDivisors A) :
    IsUnit (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) W s) := by
  exact specSectionHom_specFractionRingMap_isUnit hs W

theorem sections_fractionRing_top_injective : Function.Injective (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤) := by
  intro x y hxy
  rw [sections_fractionRing_top_eq, sections_fractionRing_top_eq] at hxy
  apply IsFractionRing.injective A (FractionRing A)
  have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom.hom hxy
  simpa using h

theorem isUnit_restrict_basicOpen (W : (specFractionRing A).Opens) (f : Γ(specFractionRing A, ⊤)) (hW : W = (specFractionRing A).basicOpen f) :
    IsUnit (((specFractionRing A).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom f) := by
  subst hW
  exact RingedSpace.isUnit_res_basicOpen _ f

theorem isEffectiveCartier_comap_fractionRingToBlowup {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf I).comap (fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I)) := by
  rw [fractionRingToBlowup_comp_toSpec]
  exact isEffectiveCartier_comap_specFractionRingMap hs

theorem ideal_comap_fractionRingToBlowup_eq_top {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) (W : (specFractionRing A).affineOpens) :
    ((Desingularization.Blowup.specIdealSheaf I).comap (fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I)).ideal W = ⊤ := by
  obtain ⟨s, hsI, hs0⟩ := hs
  rw [fractionRingToBlowup_comp_toSpec, comap_specIdealSheaf_ideal]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsI)
    (sections_fractionRing_isUnit (W : (specFractionRing A).Opens) hs0)

theorem preimage_spanChartOpen {m : ℕ} (c : Fin m → A) (hs : ∃ s ∈ spanIdeal c, s ∈ nonZeroDivisors A) (i : Fin m) :
    fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i = (specFractionRing A).basicOpen (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ (c i)) := by
  set h := fractionRingToBlowup hs with h_def
  set f := Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ (c i) with f_def
  ext w
  constructor
  · intro hw
    obtain ⟨_, ⟨V, hVaff, rfl⟩, hwV, hVle'⟩ :=
      (specFractionRing A).isBasis_affineOpens.exists_subset_of_mem_open hw (h ⁻¹ᵁ spanChartOpen c i).2
    have hVle : V ≤ h ⁻¹ᵁ spanChartOpen c i := hVle'
    have e1 := comap_specIdealSheaf_ideal_eq_span (spanIdeal c) h (spanGen c i) ⟨V, hVaff⟩ hVle
    rw [ideal_comap_fractionRingToBlowup_eq_top hs ⟨V, hVaff⟩, eq_comm,
      Ideal.span_singleton_eq_top, h_def, fractionRingToBlowup_comp_toSpec] at e1
    have e2 : Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) V (c i) =
        ((specFractionRing A).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom f :=
      sectionsRingHom_restrict _ le_top _
    have e3 := Scheme.basicOpen_of_isUnit (specFractionRing A) e1
    rw [e2, Scheme.basicOpen_res] at e3
    have : w ∈ V ⊓ (specFractionRing A).basicOpen f := by rw [e3]; exact hwV
    exact this.2
  · intro hw
    have hB : IsAffineOpen ((specFractionRing A).basicOpen f) :=
      (isAffineOpen_top (specFractionRing A)).basicOpen f
    have hunit : IsUnit (Desingularization.Blowup.sectionsRingHom (h ≫ Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c))
        ((specFractionRing A).basicOpen f) (spanGen c i : A)) := by
      rw [h_def, fractionRingToBlowup_comp_toSpec, sectionsRingHom_restrict _ le_top]
      exact isUnit_restrict_basicOpen _ f rfl
    have hmem := mem_opensRange_affineBlowupChart_of_ideal_eq_span (spanIdeal c) h
      (isEffectiveCartier_comap_fractionRingToBlowup hs) w (spanGen c i)
      ⟨⟨_, hB⟩, hw, by
        rw [ideal_comap_fractionRingToBlowup_eq_top hs ⟨_, hB⟩, eq_comm, Ideal.span_singleton_eq_top]
        exact hunit⟩
    show h.base w ∈ (Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c i) ''ᵁ ⊤)
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem isArtinianRing_sections_specFractionRing (h1 : Desingularization.FunctorialResolution.Ingredients.TotalFractionRingArtinianReduced.{u}) [IsReduced A] [IsNoetherianRing A] :
    IsArtinianRing Γ(specFractionRing A, ⊤) := by
  haveI : IsArtinianRing (FractionRing A) := (h1 A).1
  exact (Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).symm.commRingCatIsoToRingEquiv.isArtinianRing

theorem mem_nonZeroDivisors_of_isUnit_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ) {y : R}
    (hy : IsUnit (φ y)) : y ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply hφ
  rw [map_zero]
  have h0 : φ x * φ y = 0 := by rw [← map_mul, hx, map_zero]
  exact hy.mul_left_eq_zero.mp h0

private theorem isFractionRing_of_injective_of_exists_mul {D C : Type u} [CommRing D] [CommRing C]
    [IsArtinianRing C] (φ : D →+* C) (hinj : Function.Injective φ)
    (hsurj : ∀ z : C, ∃ x s : D, IsUnit (φ s) ∧ z * φ s = φ x) :
    letI := φ.toAlgebra
    IsFractionRing D C := by
  letI := φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    change z * φ d = 0 at hz
    obtain ⟨x, s, hs, hzs⟩ := hsurj z
    have hxd : x * d = 0 := by
      apply hinj
      rw [map_mul, map_zero, ← hzs, mul_right_comm, hz, zero_mul]
    have hx : x = 0 := (mem_nonZeroDivisors_iff_right.mp hd) x hxd
    rw [hx, map_zero] at hzs
    exact hs.mul_left_eq_zero.mp hzs
  · intro z
    obtain ⟨x, s, hs, hzs⟩ := hsurj z
    exact ⟨⟨x, ⟨s, mem_nonZeroDivisors_of_isUnit_map φ hinj hs⟩⟩, hzs⟩
  · intro x y hxy
    exact ⟨1, by rw [hinj hxy]⟩

private theorem isArtinianRing_of_eq_basicOpen (X : Scheme.{u}) [IsAffine X] (f : Γ(X, ⊤))
    [IsArtinianRing Γ(X, ⊤)] (V : X.Opens) (hV : V = X.basicOpen f) : IsArtinianRing Γ(X, V) := by
  subst hV
  have := (isAffineOpen_top X).isLocalization_basicOpen f
  exact IsArtinianRing.localization_artinian (Submonoid.powers f) _

private theorem res_basicOpen_facts (X : Scheme.{u}) [IsAffine X] (f : Γ(X, ⊤)) (V : X.Opens)
    (hV : V = X.basicOpen f) :
    (∀ x : Γ(X, ⊤), (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom x = 0 →
      ∃ n : ℕ, f ^ n * x = 0) ∧
    (∀ z : Γ(X, V), ∃ (x : Γ(X, ⊤)) (n : ℕ),
      z * (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (f ^ n) =
        (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom x) := by
  subst hV
  have hL := (isAffineOpen_top X).isLocalization_basicOpen f
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ x).mp hx
    exact ⟨n, hm⟩
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
    exact ⟨x, n, hz⟩

private theorem exists_mul_sections_top_eq (k : Γ(specFractionRing A, ⊤)) :
    ∃ (x u : A), u ∈ nonZeroDivisors A ∧
      k * Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ u =
        Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ x := by
  obtain ⟨⟨x, u⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors A)
    ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).hom.hom k)
  refine ⟨x, u, u.2, ?_⟩
  rw [sections_fractionRing_top_eq, sections_fractionRing_top_eq, ← hq, map_mul]
  simp

theorem isFractionRing_sections_spanChartOpen (h1 : Desingularization.FunctorialResolution.Ingredients.TotalFractionRingArtinianReduced.{u}) [IsReduced A] [IsNoetherianRing A] {m : ℕ} (c : Fin m → A)
    (hs : ∃ s ∈ spanIdeal c, s ∈ nonZeroDivisors A) (i : Fin m) :
    letI := ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom.toAlgebra
    IsFractionRing Γ(Desingularization.Blowup.affineBlowup (spanIdeal c), spanChartOpen c i) Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) := by
  have hs' := hs
  obtain ⟨s, hsI, hs0⟩ := hs'
  haveI : IsArtinianRing Γ(specFractionRing A, ⊤) := isArtinianRing_sections_specFractionRing h1
  have hV := preimage_spanChartOpen c hs i
  haveI : IsArtinianRing Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) :=
    isArtinianRing_of_eq_basicOpen _ _ _ hV
  obtain ⟨hzero, hsurj⟩ := res_basicOpen_facts _ _ _ hV
  have hbr : ∀ r : A, ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom
      ((chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom (chartRingHom (spanIdeal c) (spanGen c i) r)) =
      Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
        (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) r := by
    intro r
    have e := chartSectionsRingHom_chartRingHom (spanIdeal c) (fractionRingToBlowup hs) (spanGen c i)
      (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) le_rfl r
    rw [chartSectionsRingHom_apply, Scheme.Hom.appLE_eq_app, fractionRingToBlowup_comp_toSpec] at e
    exact e
  have hres : ∀ r : A, Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
      (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) r =
      ((specFractionRing A).presheaf.map (homOfLE (le_top : fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i ≤ ⊤)).op).hom
        (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) ⊤ r) :=
    fun r => sectionsRingHom_restrict _ le_top r
  refine isFractionRing_of_injective_of_exists_mul _ ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ : ∃ z, (chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom z = y :=
      ⟨(chartSectionsIso (spanIdeal c) (spanGen c i)).inv.hom y, by simp⟩
    obtain ⟨n, r, hzr⟩ := exists_mul_pow_eq_chartRingHom (spanIdeal c) (spanGen c i) z
    have h1' : Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
        (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) r = 0 := by
      rw [← hbr, ← hzr, map_mul, map_mul, hy, zero_mul]
    rw [hres r] at h1'
    obtain ⟨k, hk⟩ := hzero _ h1'
    have h2 : c i ^ k * r = 0 := by
      apply sections_fractionRing_top_injective
      rw [map_mul, map_pow, map_zero]
      exact hk
    have h3 : z * chartRingHom (spanIdeal c) (spanGen c i) (spanGen c i : A) ^ (n + k) = 0 := by
      rw [pow_add, ← mul_assoc, hzr, ← map_pow, ← map_mul,
        show r * (spanGen c i : A) ^ k = 0 by rw [mul_comm]; exact h2, map_zero]
    have hz0 : z = 0 := (mem_nonZeroDivisors_iff_right.mp
      (pow_mem (chartRingHom_mem_nonZeroDivisors (spanIdeal c) (spanGen c i)) (n + k))) z h3
    rw [hz0, map_zero]
  · intro z
    obtain ⟨x0, n, hz⟩ := hsurj z
    obtain ⟨x', u, hu, hk⟩ := exists_mul_sections_top_eq x0
    have hq := chartRingHom_coe_eq_chartFraction_mul (spanIdeal c) (spanGen c i) ⟨s, hsI⟩
    have e1 := congrArg (fun t => ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom
      ((chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom t)) hq
    simp only [map_mul, hbr] at e1
    have e1' : Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
        (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) s =
        ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom
            ((chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom
              (chartFraction (spanIdeal c) (spanGen c i) ⟨s, hsI⟩)) *
          Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
            (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) (c i) := e1
    have e3 := congrArg ((specFractionRing A).presheaf.map
      (homOfLE (le_top : fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i ≤ ⊤)).op).hom hk
    rw [map_mul, ← hres, ← hres] at e3
    rw [map_pow, ← hres] at hz
    refine ⟨(chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom
        (chartRingHom (spanIdeal c) (spanGen c i) x' *
          chartFraction (spanIdeal c) (spanGen c i) ⟨s, hsI⟩ ^ n),
      (chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom
        (chartRingHom (spanIdeal c) (spanGen c i) (u * s ^ n)), ?_, ?_⟩
    · rw [hbr]
      exact sections_fractionRing_isUnit _ (mul_mem hu (pow_mem hs0 n))
    · simp only [map_mul, map_pow, hbr]
      rw [e1', mul_pow]
      linear_combination (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A)
          (fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i) u *
          ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom
            ((chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom
              (chartFraction (spanIdeal c) (spanGen c i) ⟨s, hsI⟩)) ^ n) * hz +
        ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom
            ((chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom
              (chartFraction (spanIdeal c) (spanGen c i) ⟨s, hsI⟩)) ^ n * e3

end Desingularization.FunctorialResolution.AffineCharts
