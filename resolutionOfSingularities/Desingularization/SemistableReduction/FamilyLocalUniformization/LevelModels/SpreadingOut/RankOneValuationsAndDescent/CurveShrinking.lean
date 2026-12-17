import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedModelChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AgreementLocus
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.exists_eq_formUniformizer_pow_mul_unit (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {w : L.formField} (hw : w ∈ L.subfieldIntegers) (hw0 : w ≠ 0) :
    ∃ (n : ℕ) (y : L.formField), y ∈ L.subfieldIntegers ∧ y ≠ 0 ∧ y⁻¹ ∈ L.subfieldIntegers ∧ w = L.formUniformizer ^ n * y := by
  obtain ⟨e, heE, he1, hwe⟩ := hw
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at hwe
    exact hw0 ((map_eq_zero L.incl).1 hwe)
  obtain ⟨n, hn⟩ := L.toDiscretelyValuedSubfield.exists_valuation_eq_uniformizer_pow e heE he0 he1
  have hϖ0 : g.vE L.ϖ ≠ 0 := (Valuation.ne_zero_iff g.vE).2 L.ne
  have hv : g.vE (e / L.ϖ ^ n) = 1 := by
    rw [map_div₀, map_pow, hn, div_self (pow_ne_zero _ hϖ0)]
  have hmem : e / L.ϖ ^ n ∈ L.E := div_mem heE (pow_mem L.mem n)
  obtain ⟨y, hy⟩ := L.base _ hmem
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    have : e / L.ϖ ^ n = 0 := (map_eq_zero (algebraMap g.Eb K)).1 hy.symm
    rw [this, map_zero] at hv
    exact zero_ne_one hv
  refine ⟨n, y, ⟨_, hmem, hv.le, hy⟩, hy0,
    ⟨(e / L.ϖ ^ n)⁻¹, inv_mem hmem, by rw [map_inv₀, hv, inv_one], by rw [map_inv₀, map_inv₀, hy]⟩,
    L.incl.injective ?_⟩
  rw [map_mul, map_pow, L.embedding_formUniformizer_eq_uniformizer, hy, hwe, ← map_pow, ← map_mul]
  congr 1
  field_simp [L.ne]

theorem exists_isUnitIn_of_mem_span {F : Type u} [Field F] [Algebra kk F] {C S : Subalgebra kk F} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (h : C ≤ S) (Γ : Set F)
    (hΓ : Γ ⊆ C) {t : C} (ht : t ∈ Ideal.span {x : C | (x : F) ∈ Γ}) (hU : Desingularization.LogRegularModels.IsUnitIn S (t : F)) : ∃ f ∈ Γ, Desingularization.LogRegularModels.IsUnitIn S f := by
  by_contra hno
  push Not at hno
  have hsub : Γ ⊆ Desingularization.LogRegularModels.nonUnits S := fun f hf => ⟨h (hΓ hf), hno f hf⟩
  have h2 : (t : F) ∈ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.nonUnits S) := Submodule.span_mono hsub (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_of_mem_span h _ ht)
  rw [(Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).nonU_add hS] at h2
  exact h2.2 hU
end

theorem existsShrinkingOfCurveGood : Desingularization.SemistableReduction.LevelSubrings.ExistsShrinkingOfCurveGood.{u} := by
  intro kk _ _ g K _ _ L c A' hc hO hgood
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  set Γ : Set L.formField := {s | s ∈ A' ∧ s ≠ 0 ∧ ∀ S ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' s), Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S} with hΓ
  set 𝔷 : Ideal A' := Ideal.span {x : A' | (x : L.formField) ∈ Γ} with h𝔷
  let M : Submonoid A' :=
    { carrier := {x | (x : L.formField) ∈ c.Oc ∧ (x : L.formField) ≠ 0}
      mul_mem' := fun {a b} ha hb => ⟨by push_cast; exact mul_mem ha.1 hb.1, by push_cast; exact mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨by push_cast; exact one_mem _, by push_cast; exact one_ne_zero⟩ }
  have hnd : ¬ Disjoint (𝔷 : Set A') (M : Set A') := by
    intro hdis
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hSs : Desingularization.LogRegularModels.localizationAt A' P ∈ Desingularization.LogRegularModels.spec A' := ⟨P, hP, rfl⟩
    have hU : ∀ w ∈ c.Oc, w ≠ 0 → Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A' P) w := fun w hw hw0 =>
      ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ (hO hw), hw0, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem (b := (⟨w, hO hw⟩ : A')) fun hm => Set.disjoint_left.1 hPd hm ⟨hw, hw0⟩⟩
    obtain ⟨C⟩ := hgood _ hSs hU
    obtain ⟨s, hs, hUs, a₀, hlc⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint kk L.formField L.uniformizerIdeal A' _ hc hSs
      ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hO c.pis), fun _ _ => rfl⟩ C
    have hsΓ : s ∈ Γ := ⟨hs, hUs.2.1, fun S hS => by
      obtain ⟨C', -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord kk L.formField L.uniformizerIdeal _ _ _ _ _ _ _ _ _ hlc S hS
      exact ⟨C'⟩⟩
    have hsP : (⟨s, hs⟩ : A') ∈ P := hle (Ideal.subset_span hsΓ)
    have h1 : (1 : A') ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
    exact (Desingularization.SemistableReduction.LevelSubrings.mem_nonUnits_localizationAt_of_mul_eq hP (x := s) (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ hs) (a := ⟨s, hs⟩) (b := 1) h1 hsP (by simp)).2 hUs
  obtain ⟨w, hw𝔷, hwM⟩ := Set.not_disjoint_iff.1 hnd
  obtain ⟨n, y, hy, hy0, hyi, hwy⟩ := L.exists_eq_formUniformizer_pow_mul_unit (c.le hwM.1) hwM.2
  obtain ⟨a, ha, u, hu, hu0, hui, hya⟩ := c.frac y hy
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_div] at hya; exact hy0 hya
  have hai : a⁻¹ ∈ L.subfieldIntegers := by
    have : a⁻¹ = y⁻¹ * u⁻¹ := by rw [hya]; field_simp
    rw [this]; exact L.mul_mem_subfieldIntegers hyi hui
  refine ⟨a * u, mul_mem ha hu, mul_ne_zero ha0 hu0, by rw [mul_inv]; exact L.mul_mem_subfieldIntegers hai hui, fun S hS hUt hUp => ?_⟩
  have hAS := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hS
  have hSl := (hB0.spec_iff.1 hS).1
  have haS : a⁻¹ ∈ S := by
    have : a⁻¹ = u * (a * u)⁻¹ := by field_simp
    rw [this]; exact mul_mem (hAS (hO hu)) hUt.2.2
  have hUw : Desingularization.LogRegularModels.IsUnitIn S (w : L.formField) := by
    refine ⟨hAS w.2, hwM.2, ?_⟩
    have : (w : L.formField)⁻¹ = (L.formUniformizer⁻¹) ^ n * (a⁻¹ * u) := by
      rw [hwy, hya, mul_inv, inv_div, inv_pow, div_eq_mul_inv]; ring
    rw [this]
    exact mul_mem (pow_mem hUp.2.2 n) (mul_mem haS (hAS (hO hu)))
  obtain ⟨s, hsΓ, hUs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isUnitIn_of_mem_span hSl hAS Γ (fun f hf => hf.1) hw𝔷 hUw
  refine hsΓ.2.2 S ?_
  rw [(hB0.away_chart hc hsΓ.1 hsΓ.2.1).2]
  exact ⟨hS, hUs⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
