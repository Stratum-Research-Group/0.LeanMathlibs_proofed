import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartCriterion.BlowupChartCriterion
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

set_option backward.isDefEq.respectTransparency false in
theorem isIso_of_affine_of_isIso_globalSectionsMap {X' Y' : Scheme.{u}} [IsAffine X'] [IsAffine Y'] (f : X' ⟶ Y')
    [IsIso f.appTop] : IsIso f := by
  have h := Scheme.isoSpec_hom_naturality f
  have hf : f = X'.isoSpec.hom ≫ Spec.map f.appTop ≫ Y'.isoSpec.inv := by
    rw [reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

theorem isIso_functor_map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : C}
    (h : x = y) : IsIso (F.map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, F.map_id]
  infer_instance

namespace BlowupChartCriterion

def chartHom (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading J) (Desingularization.Blowup.reesGenerator J (D.chartCenter ha)) →+* Γ(X, O a) :=
  Desingularization.Blowup.chartSectionsRingHom J D.toBlowup (D.chartCenter ha) (O a) (D.le_preimage_chart_image ha)

theorem chartHom_chartRingHom (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) (r : R) :
    D.chartHom ha (Desingularization.Blowup.chartRingHom J (D.chartCenter ha) r) = Desingularization.Blowup.sectionsRingHom ρ (O a) r := by
  rw [chartHom, Desingularization.Blowup.chartSectionsRingHom_chartRingHom, D.toBlowup_comp_toSpec]

theorem pow_mul_chartHom_chartFraction (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) (j : ↥J) :
    Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * D.chartHom ha (Desingularization.Blowup.chartFraction J (D.chartCenter ha) j) = Desingularization.Blowup.sectionsRingHom ρ (O a) j := by
  have h := congrArg (D.chartHom ha)
    (Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J (D.chartCenter ha) j)
  have hc : ((D.chartCenter ha : ↥J) : R) = g a ^ d := rfl
  rw [map_mul, D.chartHom_chartRingHom, D.chartHom_chartRingHom, hc, map_pow] at h
  rw [h, mul_comm]

theorem chartHom_surjective (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Surjective (D.chartHom ha) := by
  have hnzd : Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d ∈ nonZeroDivisors Γ(X, O a) :=
    _root_.pow_mem (D.generator_mem_nonZeroDivisors a ha) d
  have hle : Subring.closure (Set.range (Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
      {c' | ∃ j ∈ J, Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' =
        Desingularization.Blowup.sectionsRingHom ρ (O a) j}) ≤ (D.chartHom ha).range := by
    rw [Subring.closure_le]
    rintro c (⟨r, rfl⟩ | ⟨j, hj, hc⟩)
    · exact ⟨_, D.chartHom_chartRingHom ha r⟩
    · refine ⟨Desingularization.Blowup.chartFraction J (D.chartCenter ha) ⟨j, hj⟩, ?_⟩
      apply (mul_cancel_left_mem_nonZeroDivisors hnzd).mp
      rw [hc]
      exact D.pow_mul_chartHom_chartFraction ha ⟨j, hj⟩
  intro c
  exact hle (D.sections_mem_closure a ha c)

theorem chartHom_injective (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Injective (D.chartHom ha) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, r, hr⟩ := Desingularization.Blowup.exists_mul_pow_eq_chartRingHom J (D.chartCenter ha) z
  have hσ : Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 := by
    rw [← D.chartHom_chartRingHom ha, ← hr, map_mul, hz, zero_mul]
  obtain ⟨m, hm⟩ := D.exists_pow_mul_eq_zero a ha r hσ
  have hc : ((D.chartCenter ha : ↥J) : R) = g a ^ d := rfl
  have hA := Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J (D.chartCenter ha)
  rw [hc] at hA
  have hdm : (g a ^ d) ^ m * r = 0 := by
    have hle : m ≤ d * m := Nat.le_mul_of_pos_left m D.exponent_pos
    rw [← pow_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, hm, mul_zero]
  have hr0 : Desingularization.Blowup.chartRingHom J (D.chartCenter ha) r = 0 := by
    have h1 := congrArg (Desingularization.Blowup.chartRingHom J (D.chartCenter ha)) hdm
    rw [map_mul, map_pow, map_zero] at h1
    exact (mem_nonZeroDivisors_iff_left.mp (_root_.pow_mem hA m)) _ h1
  rw [hc, hr0] at hr
  exact (mem_nonZeroDivisors_iff_right.mp (_root_.pow_mem hA n)) _ hr

theorem isIso_toBlowup_app (D : BlowupChartCriterion ρ s g d J O) {a : ι} (ha : a ∈ s) :
    IsIso (D.toBlowup.app (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤)) := by
  have hb : Function.Bijective (D.chartHom ha) := ⟨D.chartHom_injective ha, D.chartHom_surjective ha⟩
  have hiso : IsIso (CommRingCat.ofHom (D.chartHom ha)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have e : (Desingularization.Blowup.chartSectionsIso J (D.chartCenter ha)).hom ≫
      D.toBlowup.appLE _ (O a) (D.le_preimage_chart_image ha) = CommRingCat.ofHom (D.chartHom ha) := rfl
  rw [← e] at hiso
  have h1 : IsIso (D.toBlowup.appLE _ (O a) (D.le_preimage_chart_image ha)) :=
    IsIso.of_isIso_comp_left (Desingularization.Blowup.chartSectionsIso J (D.chartCenter ha)).hom _
  rw [Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr _ _ rfl (D.preimage_chart_image_eq ha).symm (fun f => IsIso f)).mp h1

theorem isIso_toBlowup (D : BlowupChartCriterion ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.chartCenter a.2)).opensRange = ⊤) : IsIso D.toBlowup := by
  have key := (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := D.toBlowup) _ hcov).mpr
  refine key fun i => ?_
  obtain ⟨a, ha⟩ := i
  show IsIso _
  set U := (Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha)).opensRange
  have hU : U = Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange _).symm
  have hpre : D.toBlowup ⁻¹ᵁ U = O a := by rw [hU]; exact D.preimage_chart_image_eq ha
  have hUaff : IsAffineOpen U := by
    rw [hU]; exact (isAffineOpen_top _).image_of_isOpenImmersion _
  have hPaff : IsAffineOpen (D.toBlowup ⁻¹ᵁ U) := hpre ▸ D.isAffineOpen_chart a ha
  haveI : IsAffine U.toScheme := hUaff
  haveI : IsAffine (D.toBlowup ⁻¹ᵁ U).toScheme := hPaff
  have happ : ∀ V, V = Desingularization.Blowup.affineBlowupChart J (D.chartCenter ha) ''ᵁ ⊤ →
      IsIso (D.toBlowup.app V) := by
    rintro _ rfl; exact D.isIso_toBlowup_app ha
  haveI : IsIso (D.toBlowup ∣_ U).appTop := by
    rw [morphismRestrict_appTop, eqToHom_op]
    exact IsIso.comp_isIso' (happ _ (by rw [Scheme.Opens.ι_image_top, hU])) (isIso_functor_map_eqToHom _ _)
  exact isIso_of_affine_of_isIso_globalSectionsMap _

theorem isBlowup_of_cover (D : BlowupChartCriterion ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.chartCenter a.2)).opensRange = ⊤) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (Desingularization.Blowup.specIdealSheaf J) := by
  haveI := D.isIso_toBlowup hcov
  have h := (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).iso_hom_comp
    (asIso D.toBlowup)
  rwa [asIso_hom, D.toBlowup_comp_toSpec] at h

end BlowupChartCriterion

end Desingularization.FunctorialResolution.IntegralClosurePowers
