import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsomorphisms
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIso_of_isAffine_of_isIso_app_top {X' Y' : Scheme.{u}} [IsAffine X'] [IsAffine Y'] (f : X' ⟶ Y')
    [IsIso f.appTop] : IsIso f :=
  (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme.{u})
    (arrowIsoSpecΓOfIsAffine f)).mpr (inferInstanceAs (IsIso (Spec.map f.appTop)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIso_map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : C}
    (h : x = y) : IsIso (F.map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, F.map_id]
  infer_instance

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J (D.powGenerator ha)) →+* Γ(X, O a) :=
  _root_.Desingularization.Blowup.chartSectionsRingHom J D.toAffineBlowup (D.powGenerator ha) (O a) (D.le_preimage_chart ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections_chartRingHom (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) (r : R) :
    D.chartSections ha (_root_.Desingularization.Blowup.chartRingHom J (D.powGenerator ha) r) = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) r := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections, _root_.Desingularization.Blowup.chartSectionsRingHom_chartRingHom, D.toAffineBlowup_comp_toSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.generator_pow_mul_chartSections_chartFraction (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) (j : ↥J) :
    _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * D.chartSections ha (_root_.Desingularization.Blowup.chartFraction J (D.powGenerator ha) j) = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j := by
  have h := congrArg (D.chartSections ha) (_root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J (D.powGenerator ha) j)
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections_chartRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections_chartRingHom] at h
  rw [h, mul_comm]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Surjective (D.chartSections ha) := by
  intro c
  have hc := D.mem_closure_fractions a ha c
  have hle : Subring.closure (Set.range (_root_.Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
      {c' | ∃ j ∈ J, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * c' = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j}) ≤ (D.chartSections ha).range := by
    rw [Subring.closure_le]
    rintro y (⟨r, rfl⟩ | ⟨j, hj, hjy⟩)
    · exact ⟨_, D.chartSections_chartRingHom ha r⟩
    · refine ⟨_root_.Desingularization.Blowup.chartFraction J (D.powGenerator ha) ⟨j, hj⟩, ?_⟩
      have h1 := D.generator_pow_mul_chartSections_chartFraction ha ⟨j, hj⟩
      have hnzd := _root_.pow_mem (D.generator_mem_nonZeroDivisors a ha) d
      have h2 : _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ^ d * (D.chartSections ha (_root_.Desingularization.Blowup.chartFraction J (D.powGenerator ha) ⟨j, hj⟩) - y) = 0 := by
        rw [mul_sub, h1, hjy]; simp
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ (by rw [mul_comm]; exact h2))
  obtain ⟨z, hz⟩ := hle hc
  exact ⟨z, hz⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.chartSections_injective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) : Function.Injective (D.chartSections ha) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, r, hr⟩ := _root_.Desingularization.Blowup.exists_mul_pow_eq_chartRingHom J (D.powGenerator ha) y
  have h0 : _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 := by
    rw [← D.chartSections_chartRingHom ha, ← hr, map_mul, hy, zero_mul]
  obtain ⟨m, hm⟩ := D.exists_pow_mul_eq_zero a ha r h0
  have hγ := _root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J (D.powGenerator ha)
  have h1 : _root_.Desingularization.Blowup.chartRingHom J (D.powGenerator ha) ((D.powGenerator ha : R)) ^ m * _root_.Desingularization.Blowup.chartRingHom J (D.powGenerator ha) r = 0 := by
    rw [← map_pow, ← map_mul]
    have : ((D.powGenerator ha : J) : R) ^ m * r = (g a ^ ((d - 1) * m)) * (g a ^ m * r) := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator]
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      have := D.degree_pos
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m this)]
    rw [this, hm, mul_zero, map_zero]
  have h2 : _root_.Desingularization.Blowup.chartRingHom J (D.powGenerator ha) r = 0 :=
    (mem_nonZeroDivisors_iff.mp (_root_.pow_mem hγ m)).2 _ (by rw [mul_comm]; exact h1)
  rw [h2] at hr
  exact (mem_nonZeroDivisors_iff.mp (_root_.pow_mem hγ n)).2 _ hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isIso_toAffineBlowup_app (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) {a : ι} (ha : a ∈ s) :
    IsIso (D.toAffineBlowup.app (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤)) := by
  have hb : Function.Bijective (D.chartSections ha) := ⟨D.chartSections_injective ha, D.chartSections_surjective ha⟩
  have e1 : CommRingCat.ofHom (D.chartSections ha) = (_root_.Desingularization.Blowup.chartSectionsIso J (D.powGenerator ha)).hom ≫
      D.toAffineBlowup.app (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤) ≫
        X.presheaf.map (homOfLE (D.le_preimage_chart ha)).op := by
    rfl
  have h1 : IsIso (CommRingCat.ofHom (D.chartSections ha)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  rw [e1] at h1
  have h2 : IsIso (D.toAffineBlowup.app (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator ha) ''ᵁ ⊤) ≫
      X.presheaf.map (homOfLE (D.le_preimage_chart ha)).op) :=
    IsIso.of_isIso_comp_left (_root_.Desingularization.Blowup.chartSectionsIso J (D.powGenerator ha)).hom _
  have h3 : IsIso (homOfLE (D.le_preimage_chart ha)) := by
    rw [show homOfLE (D.le_preimage_chart ha) = eqToHom (D.preimage_chart_eq ha).symm from Subsingleton.elim _ _]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (X.presheaf.map (homOfLE (D.le_preimage_chart ha)).op)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isIso_toAffineBlowup (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange = ⊤) : IsIso D.toAffineBlowup := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun a : {a // a ∈ s} => (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange) hcov fun a => ?_
  have hV : (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange = _root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2) ''ᵁ ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange _).symm
  have : IsAffine (D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange).toScheme := by
    show IsAffineOpen (D.toAffineBlowup ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange)
    rw [hV, D.preimage_chart_eq a.2]
    exact D.isAffineOpen a.1 a.2
  have : IsAffine ((_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange).toScheme :=
    isAffineOpen_opensRange _
  have : IsIso (D.toAffineBlowup ∣_ (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange).appTop := by
    rw [morphismRestrict_appTop]
    have key : ∀ W' : (_root_.Desingularization.Blowup.affineBlowup J).Opens, W' = _root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2) ''ᵁ ⊤ →
        IsIso (D.toAffineBlowup.app W') := by
      rintro W' rfl
      exact D.isIso_toAffineBlowup_app a.2
    have := key (((_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange).ι ''ᵁ ⊤) (by
      rw [Scheme.Opens.ι_image_top]; exact hV)
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
    rw [eqToHom_op]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIso_map_eqToHom _ _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIso_of_isAffine_of_isIso_app_top _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isBlowupAlongIdealSheaf_of_iSup_eq_top (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O)
    (hcov : ⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange = ⊤) :
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (_root_.Desingularization.Blowup.specIdealSheaf J) := by
  have := D.isIso_toAffineBlowup hcov
  have h := (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J).iso_hom_comp (asIso D.toAffineBlowup)
  rwa [asIso_hom, D.toAffineBlowup_comp_toSpec] at h

end

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsomorphisms
