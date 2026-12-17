import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartSpreading
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {As A' : Subalgebra kk L.formField}

def _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.levelUnits (_ : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') : Submonoid A' where
  carrier := {u | (u : L.formField) ≠ 0 ∧ (u : L.formField) ∈ L.subfieldIntegers ∧ (u : L.formField)⁻¹ ∈ L.subfieldIntegers}
  one_mem' := ⟨by simp, by simpa using L.one_mem_subfieldIntegers, by simpa using L.one_mem_subfieldIntegers⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_ne_zero ha.1 hb.1, by simpa using L.mul_mem_subfieldIntegers ha.2.1 hb.2.1,
    by simpa [mul_comm] using L.mul_mem_subfieldIntegers ha.2.2 hb.2.2⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.exists_unit_mul_isIntegral (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {x : L.formField} (hx : IsIntegral As x) :
    ∃ u ∈ A', u ≠ 0 ∧ u⁻¹ ∈ L.subfieldIntegers ∧ IsIntegral A' (u * x) := by
  let _ : Algebra A' As := (Subalgebra.inclusion h.le).toRingHom.toAlgebra
  have : IsScalarTower A' As L.formField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization h.levelUnits As := by
    refine ⟨⟨fun u => ?_, fun z => ?_, fun {a b} hab => ?_⟩⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨(u : L.formField)⁻¹, h.inv_mem u.1.2 u.2.2.1 u.2.2.2⟩, Subtype.ext ?_⟩
      exact mul_inv_cancel₀ u.2.1
    · obtain ⟨a, ha, u, hu, hu1, hui, hz⟩ := (h z).1 z.2
      by_cases hu0 : u = 0
      · refine ⟨⟨0, 1⟩, Subtype.ext ?_⟩
        show (z : L.formField) * 1 = 0
        rw [hz, hu0]; simp
      · refine ⟨⟨⟨a, ha⟩, ⟨⟨u, hu⟩, hu0, hu1, hui⟩⟩, Subtype.ext ?_⟩
        show (z : L.formField) * u = a
        rw [hz]; field_simp
    · have hab' : (a : L.formField) = b := congrArg (Subtype.val : As → L.formField) hab
      exact ⟨1, by rw [Subtype.ext hab']⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization h.levelUnits x hx
  exact ⟨m, m.1.2, m.2.1, m.2.2.2, hm⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.normalization_eq_adjoin_union (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') (hO : L.subfieldIntegers ⊆ (As : Set L.formField)) {T : Set L.formField}
    (hT : (Desingularization.LogRegularModels.normalization A' : Set L.formField) = Desingularization.LogRegularModels.spanIn A' T) :
    Desingularization.LogRegularModels.normalization As = Algebra.adjoin kk ((As : Set L.formField) ∪ T) := by
  apply le_antisymm
  · refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨u, _, hu0, hui, hux⟩ := h.exists_unit_mul_isIntegral hx
    have h1 : u * x ∈ (Desingularization.LogRegularModels.normalization A' : Set L.formField) := Algebra.subset_adjoin hux
    rw [hT] at h1
    have h2 : ∀ y ∈ Submodule.span A' T, y ∈ Algebra.adjoin kk ((As : Set L.formField) ∪ T) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin (Or.inr hy)
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul r y _ hy => exact mul_mem (Algebra.subset_adjoin (Or.inl (h.le r.2))) hy
    have h3 : x = u⁻¹ * (u * x) := by field_simp
    show x ∈ _
    rw [h3]
    exact mul_mem (Algebra.subset_adjoin (Or.inl (hO hui))) (h2 _ h1)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (show IsIntegral As x from isIntegral_algebraMap (R := As) (x := ⟨x, hx⟩))
    · have h1 : x ∈ (Desingularization.LogRegularModels.normalization A' : Set L.formField) := by rw [hT]; exact Submodule.subset_span hx
      have h2 : Desingularization.LogRegularModels.normalization A' ≤ Desingularization.LogRegularModels.normalization As :=
        Algebra.adjoin_mono fun y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_subalgebra_le h.le hy
      exact h2 h1
end

theorem eventuallyLevelNormalizationFG_of_existsFGSubalgebra (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFGSubalgebraLocalizingToLevelRing.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelNormalizationFG.{u} := by
  intro p _ kk _ _ _ g K _ _ A hA hF
  obtain ⟨L₀, h0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_isChartDefinedOver_of_fg A hA hF
  refine ⟨L₀, fun L hL => ⟨h0 L hL, ?_⟩⟩
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve hC L
  obtain ⟨chart, hfg, hfr, _, hmod⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_isLocalizationAtUnits_of_isChartDefinedOver L c A hA hF (h0 L hL)
  obtain ⟨T, hTf, hT⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk hfg hfr).2
  refine ⟨hTf.toFinset, ?_⟩
  rw [hTf.coe_toFinset]
  exact hmod.normalization_eq_adjoin_union (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A) hT

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
