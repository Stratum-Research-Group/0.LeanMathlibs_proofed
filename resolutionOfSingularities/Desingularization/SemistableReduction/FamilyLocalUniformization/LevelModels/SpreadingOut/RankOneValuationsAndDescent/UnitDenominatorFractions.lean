import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CoherentLevelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.VerticalLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.CoherentIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace LevelIdeal

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem isUnitIn_mul {R : Subalgebra kk F} {a b : F} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_mono {R S : Subalgebra kk F} (h : R ≤ S) {a : F} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem mem_spec_of_forall_eq_div_isUnitIn {A' B S : Subalgebra kk F} (hle : A' ≤ B)
    (hfr : ∀ b ∈ B, ∃ a ∈ A', ∃ v ∈ A', Desingularization.LogRegularModels.IsUnitIn B v ∧ b = a / v) (hS : S ∈ Desingularization.LogRegularModels.spec B) :
    S ∈ Desingularization.LogRegularModels.spec A' := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨hloc, hBS, hfrS⟩ := hB.spec_iff.1 hS
  refine hB.spec_iff.2 ⟨hloc, le_trans hle hBS, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrS x hx
  obtain ⟨a1, ha1, u1, hu1, hu1u, rfl⟩ := hfr a ha
  obtain ⟨b1, hb1, u2, hu2, hu2u, rfl⟩ := hfr b hb
  have hu1S := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mono hBS hu1u
  have hu2S := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mono hBS hu2u
  have hb10 : b1 ≠ 0 := fun h => hbu.2.1 (by rw [h, zero_div])
  refine ⟨a1 * u2, A'.mul_mem ha1 hu2, b1 * u1, A'.mul_mem hb1 hu1, ?_, ?_⟩
  · have : b1 * u1 = (b1 / u2) * (u2 * u1) := by field_simp [hu2u.2.1]
    rw [this]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mul hbu (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mul hu2S hu1S)
  · field_simp [hu1u.2.1, hu2u.2.1, hb10]
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_comapSubalgebra_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (hy : y ∈ L.subfieldIntegers) : y ∈ L.comapSubalgebra R := by
  obtain ⟨x, -, hx1, hxy⟩ := hy
  show L.incl y ∈ R
  rw [hxy]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R x hx1

theorem one_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : (1 : L.formField) ∈ L.subfieldIntegers :=
  ⟨1, L.E.one_mem, by simp, by simp⟩

theorem le_comapSubalgebra_of_mem_iff_exists_div {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField}
    (hiff : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u) : A' ≤ L.comapSubalgebra A :=
  fun a ha => (hiff a).2 ⟨a, ha, 1, A'.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.one_mem_subfieldIntegers L, by rw [inv_one]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.one_mem_subfieldIntegers L, by rw [div_one]⟩

theorem forall_mem_comapSubalgebra_exists_div_isUnitIn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField}
    (hiff : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u) :
    ∀ b ∈ L.comapSubalgebra A, ∃ a ∈ A', ∃ v ∈ A', Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra A) v ∧ b = a / v := by
  intro b hb
  obtain ⟨a, ha, u, hu, hu1, hu2, rfl⟩ := (hiff b).1 hb
  by_cases h0 : u = 0
  · refine ⟨0, A'.zero_mem, 1, A'.one_mem, ⟨(L.comapSubalgebra A).one_mem, one_ne_zero, by rw [inv_one]; exact (L.comapSubalgebra A).one_mem⟩, ?_⟩
    rw [h0, div_zero, zero_div]
  · exact ⟨a, ha, u, hu, ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_comapSubalgebra_of_mem_subfieldIntegers L A hu1, h0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_comapSubalgebra_of_mem_subfieldIntegers L A hu2⟩, rfl⟩

theorem comapSubalgebra_localizationAt_mem_spec {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A)
    (hiff : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u)
    {p : Ideal A} (hp : p.IsPrime) : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ Desingularization.LogRegularModels.spec A' := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spec_of_forall_eq_div_isUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.le_comapSubalgebra_of_mem_iff_exists_div hiff) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.forall_mem_comapSubalgebra_exists_div_isUnitIn hiff) ⟨_, hp.comap _, rfl⟩

theorem spanImage_spanIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (T : Set L.formField) :
    L.spanImage R (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T) := by
  apply subset_antisymm
  · show (Submodule.span R (L.incl '' _) : Set K) ⊆ (Submodule.span R (L.incl '' T) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show L.incl y ∈ Submodule.span R (L.incl '' T)
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hr : L.incl (r : L.formField) ∈ R := r.2
      have : L.incl (r • x) = (⟨L.incl r, hr⟩ : R) • L.incl x := by
        show L.incl ((r : L.formField) * x) = L.incl (r : L.formField) * L.incl x
        rw [map_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  · show (Submodule.span R (L.incl '' T) : Set K) ⊆ (Submodule.span R (L.incl '' _) : Set K)
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (Submodule.subset_span))
end

end LevelIdeal
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
