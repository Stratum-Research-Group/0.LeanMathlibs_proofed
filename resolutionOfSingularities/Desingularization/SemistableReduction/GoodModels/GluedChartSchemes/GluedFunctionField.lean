import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.ChartOpen

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Opposite
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem genericPoint_mem_chartOpen (T : Idx D) : genericPoint (gluedScheme D) ∈ chartOpen T := by
  rw [genericPoint_eq_glueGenericPoint]; exact glueGenericPoint_mem_chartOpen T

instance (T : Idx D) : Nonempty (chartOpen T) := ⟨⟨_, genericPoint_mem_chartOpen T⟩⟩

theorem isFractionField_compositum (T : Idx D) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra (cmp T.1) := by
  obtain ⟨A, hA⟩ := T.ne
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (D.chart A (T.sub hA)).2.1 x
  exact ⟨a, le_compositum hA ha, b, le_compositum hA hb, hb0, rfl⟩

instance (T : Idx D) : IsFractionRing (cmp T.1) Ks := isFractionRing_of_isFractionSubalgebra (isFractionField_compositum T)

instance (T : Idx D) : IsFractionRing Γ(gluedScheme D, chartOpen T) (gluedScheme D).functionField :=
  functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_chartOpen T)

def sectionsToCompositum (T : Idx D) : Γ(gluedScheme D, chartOpen T) ≃+* cmp T.1 := (eT T).commRingCatIsoToRingEquiv

theorem sectionsToCompositum_apply (T : Idx D) (a : Γ(gluedScheme D, chartOpen T)) : sectionsToCompositum T a = (eT T).hom a := by
  rw [sectionsToCompositum, ← RingEquiv.coe_toRingHom, Iso.commRingCatIsoToRingEquiv_toRingHom]

theorem coe_ofHom_inclusion {A B : Subalgebra vk.integer Ks} (h : A ≤ B) (x : A) :
    ((ConcreteCategory.hom (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom) x : B) : Ks) = x := rfl

theorem sectionsToCompositum_restrict {T T' : Idx D} (f : T ⟶ T') (a : Γ(gluedScheme D, chartOpen T')) :
    (sectionsToCompositum T ((gluedScheme D).presheaf.map (homOfLE (chartOpen_mono f)).op a) : Ks) = (sectionsToCompositum T' a : Ks) := by
  have h := chartSectionsIso_conj_restrict f
  rw [Iso.inv_comp_eq] at h
  have h2 := ConcreteCategory.congr_hom h a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  rw [sectionsToCompositum_apply, sectionsToCompositum_apply, h2]
  exact coe_ofHom_inclusion _ _

def baseIndex (D : Charts vk Ks) : Idx D := Classical.choice nonempty_chartIndex

def functionFieldEquiv (D : Charts vk Ks) : (gluedScheme D).functionField ≃+* Ks :=
  IsFractionRing.ringEquivOfRingEquiv (sectionsToCompositum (baseIndex D))

abbrev chartGerm (T : Idx D) : Γ(gluedScheme D, chartOpen T) →+* (gluedScheme D).functionField :=
  ((gluedScheme D).presheaf.germ (chartOpen T) (genericPoint (gluedScheme D)) (genericPoint_mem_chartOpen T)).hom

theorem chartGerm_restrict {T T' : Idx D} (f : T ⟶ T') (a : Γ(gluedScheme D, chartOpen T')) :
    chartGerm T ((gluedScheme D).presheaf.map (homOfLE (chartOpen_mono f)).op a) = chartGerm T' a := by
  simp only [chartGerm]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem functionFieldEquiv_chartGerm_baseIndex (a : Γ(gluedScheme D, chartOpen (baseIndex D))) : functionFieldEquiv D (chartGerm (baseIndex D) a) = sectionsToCompositum (baseIndex D) a :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (sectionsToCompositum (baseIndex D)) a

theorem functionFieldEquiv_chartGerm (T : Idx D) (a : Γ(gluedScheme D, chartOpen T)) : functionFieldEquiv D (chartGerm T a) = sectionsToCompositum T a := by
  let S := Idx.union T (baseIndex D)
  let f1 : S ⟶ T := homOfLE (Idx.subset_union_left T (baseIndex D))
  let f2 : S ⟶ baseIndex D := homOfLE (Idx.subset_union_right T (baseIndex D))

  let χ : cmp S.1 →+* Ks := (functionFieldEquiv D).toRingHom.comp ((chartGerm S).comp (sectionsToCompositum S).symm.toRingHom)
  have hχ0 : ∀ b : Γ(gluedScheme D, chartOpen (baseIndex D)), χ ((sectionsToCompositum S) ((gluedScheme D).presheaf.map (homOfLE (chartOpen_mono f2)).op b)) = sectionsToCompositum (baseIndex D) b := by
    intro b
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rw [chartGerm_restrict f2, functionFieldEquiv_chartGerm_baseIndex]
  have hχ1 : ∀ c : cmp (baseIndex D).1, ∀ z : cmp S.1, (z : Ks) = c → χ z = c := by
    intro c z hz
    have := hχ0 ((sectionsToCompositum (baseIndex D)).symm c)
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this]
    congr 1
    apply Subtype.ext
    rw [hz, sectionsToCompositum_restrict f2, RingEquiv.apply_symm_apply]
  have hχ : ∀ z : cmp S.1, χ z = z := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := isFractionField_compositum (baseIndex D) (z : Ks)
    have hmS := compositum_mono (Idx.subset_union_right T (baseIndex D))
    have ea := hχ1 ⟨a, ha⟩ ⟨a, hmS ha⟩ rfl
    have eb := hχ1 ⟨b, hb⟩ ⟨b, hmS hb⟩ rfl
    have hzb : z * ⟨b, hmS hb⟩ = ⟨a, hmS ha⟩ := Subtype.ext (by
      show (z : Ks) * b = a
      rw [hz, div_mul_cancel₀ _ hb0])
    have := congrArg χ hzb
    rw [map_mul, ea, eb] at this
    simp only at this
    rw [hz, ← this, mul_div_cancel_right₀ _ hb0]
  have := hχ (sectionsToCompositum S ((gluedScheme D).presheaf.map (homOfLE (chartOpen_mono f1)).op a))
  simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  rw [chartGerm_restrict f1] at this
  rw [this, sectionsToCompositum_restrict f1]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
