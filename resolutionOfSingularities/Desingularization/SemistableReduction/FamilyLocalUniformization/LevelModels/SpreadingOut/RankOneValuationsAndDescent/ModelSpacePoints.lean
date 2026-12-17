import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem modelSpacePointsAreLevelForms : Desingularization.SemistableReduction.LevelSubrings.ModelSpacePointsAreLevelForms.{u} := by
  intro kk _ _ g K _ _ L X d S hS hO
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS
  obtain ⟨q, hq, rfl⟩ := (d.mod A hA).mem_spec_of_subfieldIntegers_subset hSA hO
  obtain ⟨p, hp, hpq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L (d.ch A hA).2 hq
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ?_, ?_⟩
  · rw [d.cov]
    exact Set.mem_iUnion₂.2 ⟨A, hA, p, hp, rfl⟩
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L (d.ch A hA).2 hp, hpq]

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.PointedAffineCurve.subfieldIntegers_subset_of_formUniformizer_mem_nonUnits {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (c : L.PointedAffineCurve) {S : Subalgebra kk L.formField} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hle : c.Oc ≤ S)
    (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S) : L.subfieldIntegers ⊆ (S : Set L.formField) := by
  intro y hy
  obtain ⟨a, ha, u, hu, hu0, hui, rfl⟩ := c.frac y hy
  obtain ⟨e, z, hz, hue⟩ := c.res u hu
  have he : e ≠ 0 := L.residue_ne_zero_of_inv_mem hu0 hui (c.le hz) hue
  have he' : algebraMap kk L.formField e ≠ 0 := by
    rw [Ne, map_eq_zero]; exact he
  have hinv : (algebraMap kk L.formField e)⁻¹ ∈ S := by
    rw [← map_inv₀]; exact S.algebraMap_mem _
  have hx : (algebraMap kk L.formField e)⁻¹ * u ∈ S := S.mul_mem hinv (hle hu)
  have huS : u⁻¹ ∈ S := by
    rcases hloc _ hx with h | h
    · have : u⁻¹ = ((algebraMap kk L.formField e)⁻¹ * u)⁻¹ * (algebraMap kk L.formField e)⁻¹ := by
        field_simp
      rw [this]; exact S.mul_mem h.2.2 hinv
    · exfalso
      apply hpi.2
      have h1 : 1 - (algebraMap kk L.formField e)⁻¹ * u = L.formUniformizer * (-((algebraMap kk L.formField e)⁻¹ * z)) := by
        rw [hue]; field_simp; ring
      have hw : -((algebraMap kk L.formField e)⁻¹ * z) ∈ S := S.neg_mem (S.mul_mem hinv (hle hz))
      rw [h1] at h
      have hp0 : L.formUniformizer ≠ 0 := left_ne_zero_of_mul h.2.1
      refine ⟨hpi.1, hp0, ?_⟩
      have : L.formUniformizer⁻¹ = (L.formUniformizer * (-((algebraMap kk L.formField e)⁻¹ * z)))⁻¹ * (-((algebraMap kk L.formField e)⁻¹ * z)) := by
        have hw0 := right_ne_zero_of_mul h.2.1
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
      rw [this]; exact S.mul_mem h.2.2 hw
  rw [div_eq_mul_inv]
  exact S.mul_mem (hle ha) huS

theorem isVertical_of_formUniformizer_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (h : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R)) : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := by
  refine ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun hU => h.2 ?_⟩
  obtain ⟨y, _, hy1, hπ⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  have hp0 : L.formUniformizer ≠ 0 := by
    intro h0
    have := L.embedding_formUniformizer_eq_uniformizer
    rw [h0, map_zero] at this
    exact L.ne ((map_eq_zero (algebraMap g.Eb K)).1 this.symm)
  refine ⟨h.1, hp0, ?_⟩
  show L.incl L.formUniformizer⁻¹ ∈ R
  have hy0 : y ≠ 0 := fun h0 => g.π_ne (by rw [hπ, h0, mul_zero])
  have : L.incl L.formUniformizer⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [map_inv₀, L.embedding_formUniformizer_eq_uniformizer, ← map_inv₀, ← map_inv₀, ← map_mul]
    congr 1
    rw [hπ, mul_inv, mul_comm L.ϖ⁻¹, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  rw [this]
  exact R.mul_mem (R.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hU.2.2
end

theorem nonUnitUniformizerPointsAreVertical : Desingularization.SemistableReduction.LevelSubrings.NonUnitUniformizerPointsAreVertical.{u} := by
  intro kk _ _ g K _ _ L X d S hS hpi
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).spec_iff.1 hSA).1
  have hO : L.subfieldIntegers ⊆ (S : Set L.formField) := d.c.subfieldIntegers_subset_of_formUniformizer_mem_nonUnits hloc (le_trans (d.mO A hA) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hSA)) hpi
  obtain ⟨R, hR, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.modelSpacePointsAreLevelForms kk g K L X d S hS hO
  exact ⟨R, hR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_formUniformizer_mem_nonUnits L hpi, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
