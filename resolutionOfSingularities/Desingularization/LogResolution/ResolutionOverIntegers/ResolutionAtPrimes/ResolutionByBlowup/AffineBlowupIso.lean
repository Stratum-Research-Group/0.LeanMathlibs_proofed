import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.LocalBlowupCriterion
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

set_option backward.isDefEq.respectTransparency false in
theorem isIso_of_isAffine_of_isIso_appTop {X' Y' : Scheme.{u}} [IsAffine X'] [IsAffine Y'] (f : X' ⟶ Y')
    [IsIso f.appTop] : IsIso f :=
  (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme.{u})
    (arrowIsoSpecΓOfIsAffine f)).mpr (inferInstanceAs (IsIso (Spec.map f.appTop)))

theorem isIso_map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : C}
    (h : x = y) : IsIso (F.map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, F.map_id]
  infer_instance

namespace LocalBlowupCriterion

def chartRingHom (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading J) (Desingularization.Blowup.reesGenerator J (D.genPow ha)) →+* Γ(X, O a) :=
  Desingularization.Blowup.chartSectionsRingHom J D.toAffineBlowup (D.genPow ha) (O a) (D.le_preimage_image_affineBlowupChart ha)

theorem chartRingHom_apply_chartRingHom (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) (r : R) :
    D.chartRingHom ha (Desingularization.Blowup.chartRingHom J (D.genPow ha) r) = Desingularization.Blowup.sectionsRingHom ρ (O a) r := by
  rw [chartRingHom, Desingularization.Blowup.chartSectionsRingHom_chartRingHom, D.toAffineBlowup_comp_toSpec]

theorem sectionsRingHom_pow_mul_chartRingHom_chartFraction (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) (j : ↥J) :
    Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * D.chartRingHom ha (Desingularization.Blowup.chartFraction J (D.genPow ha) j) = Desingularization.Blowup.sectionsRingHom ρ (O a) j := by
  have h := congrArg (D.chartRingHom ha) (Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J (D.genPow ha) j)
  rw [map_mul, chartRingHom_apply_chartRingHom, chartRingHom_apply_chartRingHom] at h
  rw [h, mul_comm]
  simp [genPow, map_pow]

theorem chartRingHom_surjective (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Surjective (D.chartRingHom ha) := by
  intro c
  have hc := D.hc2 a ha c
  have hle : Subring.closure (Set.range (Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
      {c' | ∃ j ∈ J, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' = Desingularization.Blowup.sectionsRingHom ρ (O a) j}) ≤ (D.chartRingHom ha).range := by
    rw [Subring.closure_le]
    rintro y (⟨r, rfl⟩ | ⟨j, hj, hjy⟩)
    · exact ⟨_, D.chartRingHom_apply_chartRingHom ha r⟩
    · refine ⟨Desingularization.Blowup.chartFraction J (D.genPow ha) ⟨j, hj⟩, ?_⟩
      have h1 := D.sectionsRingHom_pow_mul_chartRingHom_chartFraction ha ⟨j, hj⟩
      have hnzd := _root_.pow_mem (D.hα a ha) d
      have h2 : Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * (D.chartRingHom ha (Desingularization.Blowup.chartFraction J (D.genPow ha) ⟨j, hj⟩) - y) = 0 := by
        rw [mul_sub, h1, hjy]; simp
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ (by rw [mul_comm]; exact h2))
  obtain ⟨z, hz⟩ := hle hc
  exact ⟨z, hz⟩

theorem chartRingHom_injective (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Injective (D.chartRingHom ha) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, r, hr⟩ := Desingularization.Blowup.exists_mul_pow_eq_chartRingHom J (D.genPow ha) y
  have h0 : Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 := by
    rw [← D.chartRingHom_apply_chartRingHom ha, ← hr, map_mul, hy, zero_mul]
  obtain ⟨m, hm⟩ := D.h4 a ha r h0
  have hγ := Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J (D.genPow ha)
  have h1 : Desingularization.Blowup.chartRingHom J (D.genPow ha) ((D.genPow ha : R)) ^ m * Desingularization.Blowup.chartRingHom J (D.genPow ha) r = 0 := by
    rw [← map_pow, ← map_mul]
    have : ((D.genPow ha : J) : R) ^ m * r = (g a ^ ((d - 1) * m)) * (g a ^ m * r) := by
      simp only [genPow]
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      have := D.hd
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m this)]
    rw [this, hm, mul_zero, map_zero]
  have h2 : Desingularization.Blowup.chartRingHom J (D.genPow ha) r = 0 :=
    (mem_nonZeroDivisors_iff.mp (_root_.pow_mem hγ m)).2 _ (by rw [mul_comm]; exact h1)
  rw [h2] at hr
  exact (mem_nonZeroDivisors_iff.mp (_root_.pow_mem hγ n)).2 _ hr

theorem isIso_app_toAffineBlowup (D : LocalBlowupCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    IsIso (D.toAffineBlowup.app (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤)) := by
  have hb : Function.Bijective (D.chartRingHom ha) := ⟨D.chartRingHom_injective ha, D.chartRingHom_surjective ha⟩
  have e1 : CommRingCat.ofHom (D.chartRingHom ha) = (Desingularization.Blowup.chartSectionsIso J (D.genPow ha)).hom ≫
      D.toAffineBlowup.app (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤) ≫
        X.presheaf.map (homOfLE (D.le_preimage_image_affineBlowupChart ha)).op := by
    rfl
  have h1 : IsIso (CommRingCat.ofHom (D.chartRingHom ha)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  rw [e1] at h1
  have h2 : IsIso (D.toAffineBlowup.app (Desingularization.Blowup.affineBlowupChart J (D.genPow ha) ''ᵁ ⊤) ≫
      X.presheaf.map (homOfLE (D.le_preimage_image_affineBlowupChart ha)).op) :=
    IsIso.of_isIso_comp_left (Desingularization.Blowup.chartSectionsIso J (D.genPow ha)).hom _
  have h3 : IsIso (homOfLE (D.le_preimage_image_affineBlowupChart ha)) := by
    rw [show homOfLE (D.le_preimage_image_affineBlowupChart ha) = eqToHom (D.preimage_image_affineBlowupChart_eq ha).symm from Subsingleton.elim _ _]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (X.presheaf.map (homOfLE (D.le_preimage_image_affineBlowupChart ha)).op)

theorem isIso_toAffineBlowup (D : LocalBlowupCriterion ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange = ⊤) : IsIso D.toAffineBlowup := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun a : {a // a ∈ s} => (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange) hcov fun a => ?_
  have hV : (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange = Desingularization.Blowup.affineBlowupChart J (D.genPow a.2) ''ᵁ ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange _).symm
  have : IsAffine (D.toAffineBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange).toScheme := by
    show IsAffineOpen (D.toAffineBlowup ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange)
    rw [hV, D.preimage_image_affineBlowupChart_eq a.2]
    exact D.hO a.1 a.2
  have : IsAffine ((Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange).toScheme :=
    isAffineOpen_opensRange _
  have : IsIso (D.toAffineBlowup ∣_ (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange).appTop := by
    rw [morphismRestrict_appTop]
    have key : ∀ W' : (Desingularization.Blowup.affineBlowup J).Opens, W' = Desingularization.Blowup.affineBlowupChart J (D.genPow a.2) ''ᵁ ⊤ →
        IsIso (D.toAffineBlowup.app W') := by
      rintro W' rfl
      exact D.isIso_app_toAffineBlowup a.2
    have := key (((Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange).ι ''ᵁ ⊤) (by
      rw [Scheme.Opens.ι_image_top]; exact hV)
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
    rw [eqToHom_op]
    exact isIso_map_eqToHom _ _
  exact isIso_of_isAffine_of_isIso_appTop _

theorem isBlowupAlongIdealSheaf_of_iSup_opensRange_eq_top (D : LocalBlowupCriterion ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange = ⊤) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (Desingularization.Blowup.specIdealSheaf J) := by
  have := D.isIso_toAffineBlowup hcov
  have h := (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).iso_hom_comp (asIso D.toAffineBlowup)
  rwa [asIso_hom, D.toAffineBlowup_comp_toSpec] at h

end LocalBlowupCriterion

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
