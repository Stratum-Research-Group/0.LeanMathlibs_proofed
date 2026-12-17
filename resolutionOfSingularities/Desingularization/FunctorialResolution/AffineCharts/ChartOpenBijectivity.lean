import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.FractionRingToBlowup
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

variable {A : Type u} [CommRing A]

private lemma exists_common_pow_mul_eq {R : Type u} [CommRing R] (κ : A →+* R) (t : A)
    (hsurj : ∀ r, ∃ (a : A) (n : ℕ), r * κ t ^ n = κ a) (c : ℕ → R) (s : Finset ℕ) :
    ∃ n : ℕ, ∀ i ∈ s, ∃ a : A, c i * κ t ^ n = κ a := by
  classical
  refine Finset.induction_on s ⟨0, by simp⟩ ?_
  intro j s _ ih
  obtain ⟨n, hn⟩ := ih
  obtain ⟨b, m, hb⟩ := hsurj (c j)
  refine ⟨n + m, fun i hi => ?_⟩
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact ⟨b * t ^ n, by rw [map_mul, map_pow, ← hb, pow_add]; ring⟩
  · obtain ⟨a, ha⟩ := hn i hi
    exact ⟨a * t ^ m, by rw [map_mul, map_pow, ← ha, pow_add]; ring⟩

theorem bijective_of_fractionRing_presentation {R S : Type u} [CommRing R] [CommRing S] (κ : A →+* R) (φ : R →+* S) (e : S ≃+* FractionRing A)
    (hcomp : ∀ a, e (φ (κ a)) = algebraMap A (FractionRing A) a) (t : A) (hcond : IsConductorElement t)
    (hunit : IsUnit (κ t)) (hsurj : ∀ r, ∃ (a : A) (n : ℕ), r * κ t ^ n = κ a) :
    letI := φ.toAlgebra
    Function.Bijective (algebraMap R (integralClosure R S)) := by
  let _i : Algebra R S := φ.toAlgebra
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨a, n, ha⟩ := hsurj r
    have h1 : algebraMap A (FractionRing A) a = 0 := by
      rw [← hcomp, ← ha, map_mul, hr, zero_mul, map_zero]
    have h2 : a = 0 := IsFractionRing.injective A (FractionRing A) (by rw [h1, map_zero])
    rw [h2, map_zero] at ha
    exact (hunit.pow n).mul_left_eq_zero.mp ha
  constructor
  · intro r₁ r₂ h
    apply hφ
    have h' := congrArg Subtype.val h
    exact h'
  · rintro ⟨x, hx⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · have hS : Subsingleton S := by
        refine subsingleton_of_zero_eq_one ?_
        rw [← map_zero φ, ← map_one φ, Subsingleton.elim (0 : R) 1]
      exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
    obtain ⟨p, hpm, hp⟩ := hx
    obtain ⟨n, hn⟩ := exists_common_pow_mul_eq κ t hsurj p.coeff p.support
    have hc : ∀ i, ∃ a : A, p.coeff i * κ t ^ n = κ a := by
      intro i
      by_cases hi : i ∈ p.support
      · exact hn i hi
      · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hi, zero_mul, map_zero]⟩
    have hq : p.scaleRoots (κ t ^ n) ∈ Polynomial.lifts κ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      rw [Polynomial.coeff_scaleRoots]
      rcases Nat.eq_zero_or_pos (p.natDegree - i) with h0 | hpos
      · rw [h0, pow_zero, mul_one]
        by_cases hi : i = p.natDegree
        · subst hi
          rw [hpm.coeff_natDegree]
          exact ⟨1, map_one κ⟩
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact ⟨0, map_zero κ⟩
      · obtain ⟨a, ha⟩ := hc i
        refine ⟨a * (t ^ n) ^ (p.natDegree - i - 1), ?_⟩
        rw [map_mul, map_pow, map_pow, ← ha, mul_assoc, ← pow_succ',
          show p.natDegree - i - 1 + 1 = p.natDegree - i by omega]
    obtain ⟨Q, hQmap, -, hQm⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic hq ((Polynomial.monic_scaleRoots_iff _).mpr hpm)
    have hw : Polynomial.eval₂ φ (φ (κ t ^ n) * x) (p.scaleRoots (κ t ^ n)) = 0 :=
      Polynomial.scaleRoots_eval₂_eq_zero φ hp
    have hcompe : algebraMap A (FractionRing A) = (e : S →+* FractionRing A).comp (φ.comp κ) := by
      ext a
      simp [hcomp]
    have hint : IsIntegral A (e (φ (κ t ^ n) * x)) := by
      refine ⟨Q, hQm, ?_⟩
      have h1 := Polynomial.hom_eval₂ Q (φ.comp κ) (e : S →+* FractionRing A) (φ (κ t ^ n) * x)
      rw [← hcompe, RingEquiv.coe_toRingHom] at h1
      rw [← h1, ← Polynomial.eval₂_map, hQmap, hw, map_zero]
    obtain ⟨a, ha⟩ := hcond _ ((mem_integralClosure_iff A (FractionRing A)).mpr hint)
    have hx' : φ (κ a) = φ (κ t) * (φ (κ t ^ n) * x) := by
      apply e.injective
      rw [hcomp, ha, ← hcomp t, ← map_mul]
    refine ⟨κ a * ↑(hunit.unit⁻¹) ^ (n + 1), Subtype.ext ?_⟩
    change φ (κ a * ↑(hunit.unit⁻¹) ^ (n + 1)) = x
    have hinv : φ (κ t) * φ ↑(hunit.unit⁻¹) = 1 := by
      rw [← map_mul, hunit.mul_val_inv, map_one]
    rw [map_mul, hx', map_pow, map_pow]
    calc φ (κ t) * (φ (κ t) ^ n * x) * φ ↑(hunit.unit⁻¹) ^ (n + 1)
        = (φ (κ t) * φ ↑(hunit.unit⁻¹)) ^ (n + 1) * x := by ring
      _ = x := by rw [hinv, one_pow, one_mul]

theorem isIso_of_isIso_comp_eqToHom {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (p : Y = Z)
    (h : IsIso (f ≫ eqToHom p)) : IsIso f := by
  subst p
  simpa using h

private lemma sectionsRingHom_preimage_apply {W : Scheme} (g : W ⟶ Spec (CommRingCat.of A))
    (U : (Spec (CommRingCat.of A)).Opens) (b : A) :
    sectionsRingHom g (g ⁻¹ᵁ U) b = (g.app U).hom
      (((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom b)) := by
  have h := Scheme.Hom.map_appLE g (U := U) (U' := ⊤) (V := g ⁻¹ᵁ U) le_rfl (homOfLE le_top).op
  rw [sectionsRingHom_apply, ← h, Scheme.Hom.app_eq_appLE]
  rfl

private lemma app_sectionsRingHom {X W : Scheme} (h : X ⟶ W) (g : W ⟶ Spec (CommRingCat.of A))
    (V : W.Opens) (a : A) :
    (h.app V).hom (sectionsRingHom g V a) = sectionsRingHom (h ≫ g) (h ⁻¹ᵁ V) a := by
  rw [sectionsRingHom_apply, sectionsRingHom_apply, Scheme.Hom.app_eq_appLE,
    ← Scheme.Hom.appLE_comp_appLE]
  rfl

theorem blowupChartOpen_iso_of_preimage_eq_top {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) (t : A) (ht : t ∈ I) (hcond : IsConductorElement t)
    (D : (Spec (CommRingCat.of A)).Opens)
    (hD : (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom t) = D)
    (hW : fractionRingToBlowup hs ⁻¹ᵁ (Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ D) = ⊤) :
    letI := ((fractionRingToBlowup hs).app (Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ D)).hom.toAlgebra
    Function.Bijective (algebraMap Γ(Desingularization.Blowup.affineBlowup I, Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ D)
      (integralClosure Γ(Desingularization.Blowup.affineBlowup I, Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ D)
        Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ (Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ D)))) := by
  subst hD
  set f : Γ(Spec (CommRingCat.of A), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom t with hf
  have hDt : (Spec (CommRingCat.of A)).basicOpen f = PrimeSpectrum.basicOpen t :=
    basicOpen_eq_of_affine (R := CommRingCat.of A) t
  have hbl : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (AffineBlowup.toSpec I)
      (specIdealSheaf I) :=
    isBlowupAlongIdealSheaf_affineBlowup_toSpec I
  have hres : IsIso (AffineBlowup.toSpec I ∣_ (Spec (CommRingCat.of A)).basicOpen f) :=
    Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support hbl _
      (fun x hx => not_mem_support_of_mem_basicOpen t ht x (by rw [← hDt]; exact hx))
  have happ : IsIso ((AffineBlowup.toSpec I).app ((Spec (CommRingCat.of A)).basicOpen f)) := by
    have h1 : IsIso ((AffineBlowup.toSpec I ∣_ (Spec (CommRingCat.of A)).basicOpen f).app ⊤) :=
      inferInstance
    rw [morphismRestrict_app, eqToHom_op, eqToHom_map] at h1
    have h2 := isIso_of_isIso_comp_eqToHom _ _ h1
    have key : ∀ {V V' : (Spec (CommRingCat.of A)).Opens}, V = V' →
        IsIso ((AffineBlowup.toSpec I).app V) → IsIso ((AffineBlowup.toSpec I).app V') := by
      rintro V V' rfl h
      exact h
    exact key (Scheme.Opens.ι_image_top _) h2
  set D := (Spec (CommRingCat.of A)).basicOpen f with hDdef
  have hle : fractionRingToBlowup hs ⁻¹ᵁ AffineBlowup.toSpec I ⁻¹ᵁ D ≤ ⊤ := le_top
  let res := (specFractionRing A).presheaf.map (homOfLE hle).op
  have hresIso : IsIso res := by
    have h : homOfLE hle = eqToHom hW := Subsingleton.elim _ _
    simp only [res, h, eqToHom_op, eqToHom_map]
    infer_instance
  let e := ((asIso res).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).commRingCatIsoToRingEquiv
  have he : ∀ y, e (res.hom ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom y)) = y := by
    intro y
    change (Scheme.ΓSpecIso _).hom.hom ((inv res).hom (res.hom _)) = y
    simp
  have hκ := fun b => sectionsRingHom_preimage_apply (AffineBlowup.toSpec I) D b
  have hloc := (isAffineOpen_top (Spec (CommRingCat.of A))).isLocalization_basicOpen f
  refine bijective_of_fractionRing_presentation
    (sectionsRingHom (AffineBlowup.toSpec I) (AffineBlowup.toSpec I ⁻¹ᵁ D))
    ((fractionRingToBlowup hs).app (AffineBlowup.toSpec I ⁻¹ᵁ D)).hom e ?_ t hcond ?_ ?_
  · intro a
    rw [app_sectionsRingHom, fractionRingToBlowup_comp_toSpec, specSectionHom_specFractionRingMap]
    exact he _
  · rw [hκ]
    exact (IsLocalization.map_units (M := Submonoid.powers f) (S := Γ(Spec (CommRingCat.of A), D))
      ⟨f, Submonoid.mem_powers f⟩).map ((AffineBlowup.toSpec I).app D).hom
  · intro r
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f)
      ((inv ((AffineBlowup.toSpec I).app D)).hom r)
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom y, n, ?_⟩
    have hy' : (inv ((AffineBlowup.toSpec I).app D)).hom r *
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom (f ^ n) =
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom y := hy
    have hΓ : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom y) = y := by simp
    rw [hκ, hκ, hΓ]
    calc r * (((AffineBlowup.toSpec I).app D).hom
          (((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom f)) ^ n
        = ((AffineBlowup.toSpec I).app D).hom ((inv ((AffineBlowup.toSpec I).app D)).hom r *
          ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom (f ^ n)) := by
          rw [map_mul, map_pow, map_pow]
          simp
      _ = _ := by rw [hy']

theorem bijective_blowupChartOpen [IsReduced A] [IsNoetherianRing A] {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A)
    (t : A) (ht : t ∈ I) (htn : t ∈ nonZeroDivisors A) (hcond : IsConductorElement t) :
    letI := ((fractionRingToBlowup hs).app (blowupChartOpen I t)).hom.toAlgebra
    Function.Bijective (algebraMap Γ(Desingularization.Blowup.affineBlowup I, blowupChartOpen I t)
      (integralClosure Γ(Desingularization.Blowup.affineBlowup I, blowupChartOpen I t) Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ blowupChartOpen I t))) := by
  have hW : fractionRingToBlowup hs ⁻¹ᵁ blowupChartOpen I t = ⊤ :=
    eq_top_iff.mpr (fun y _ => fractionRingToBlowup_mem_blowupChartOpen hs t htn y)
  exact blowupChartOpen_iso_of_preimage_eq_top hs t ht hcond (PrimeSpectrum.basicOpen t)
    (basicOpen_eq_of_affine (R := CommRingCat.of A) t) hW

end Desingularization.FunctorialResolution.AffineCharts
