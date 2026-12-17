import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelChartOverCurve
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.ValuedGround.exists_valuation_mul_uniformizer_pow_le_one (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (e : g.Eb) : ∃ n : ℕ, g.vE (e * g.π ^ n) ≤ 1 := by
  by_cases he : e = 0
  · exact ⟨0, by rw [he, zero_mul, map_zero]; exact zero_le_one⟩
  have hv : g.vE e ≠ 0 := (Valuation.ne_zero_iff g.vE).2 he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (inv_ne_zero hv)) g.π_lt
  refine ⟨n, ?_⟩
  rw [map_mul, map_pow]
  calc g.vE e * g.vE g.π ^ n ≤ g.vE e * (g.vE e)⁻¹ := mul_le_mul_right hn.le _
    _ = 1 := mul_inv_cancel₀ hv

theorem algebraMap_mem_subalgebra_of_inv_uniformizer_mem (D : Subalgebra g.vE.integer K) (h : (algebraMap g.Eb K g.π)⁻¹ ∈ D) (e : g.Eb) : algebraMap g.Eb K e ∈ D := by
  obtain ⟨n, hn⟩ := g.exists_valuation_mul_uniformizer_pow_le_one e
  have h0 : algebraMap g.Eb K g.π ≠ 0 := by simpa using g.π_ne
  have : algebraMap g.Eb K e = algebraMap g.Eb K (e * g.π ^ n) * ((algebraMap g.Eb K g.π)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h0), mul_one]
  rw [this]
  exact mul_mem (D.algebraMap_mem (⟨_, hn⟩ : g.vE.integer)) (pow_mem h n)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.inv_mem_constants (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {z : L.formField} (hz : z ∈ L.familyConstants) : z⁻¹ ∈ L.familyConstants := by
  obtain ⟨e, he, hze⟩ := hz
  exact ⟨e⁻¹, inv_mem he, by rw [map_inv₀, map_inv₀, hze]⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_constants_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {z : L.formField} (hz : z ∈ L.subfieldIntegers) : z ∈ L.familyConstants := by
  obtain ⟨e, he, -, hze⟩ := hz
  exact ⟨e, he, hze⟩

variable (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.formField) (Ws : Fin d → L.formField)

noncomputable def chartGenerators (πi : L.formField) (Ys : Finset L.formField) : Finset L.formField := by
  classical
  exact {πi} ∪ Finset.univ.image ys ∪ Finset.univ.image Ws ∪ Ys

theorem coe_chartGenerators (πi : L.formField) (Ys : Finset L.formField) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartGenerators L ys Ws πi Ys : Set L.formField) = {πi} ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set L.formField) := by
  classical
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartGenerators, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem eq_adjoin_chartGenerators {B : Subalgebra g.vE.integer K} (hle : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws) ≤ B) (πi : L.formField)
    (hπi : L.incl πi = (algebraMap g.Eb K g.π)⁻¹) (Ys : Finset L.formField) (Y : Set B)
    (hY1 : ∀ b ∈ Y, ∃ z ∈ Ys, L.incl z = b) (hY2 : ∀ z ∈ Ys, ∃ b ∈ Y, (b : K) = L.incl z)
    (hgen : Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) = ⊤) :
    B = Algebra.adjoin g.vE.integer (L.incl '' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartGenerators L ys Ws πi Ys : Set L.formField)) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_chartGenerators]
  set D := Algebra.adjoin g.vE.integer (L.incl '' ({πi} ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set L.formField))) with hD
  have hπD : (algebraMap g.Eb K g.π)⁻¹ ∈ D := by
    rw [← hπi]; exact Algebra.subset_adjoin ⟨πi, Or.inl (Or.inl (Or.inl rfl)), rfl⟩
  have hCoordSubalgLeD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws) ≤ D := by
    refine Algebra.adjoin_le ?_
    rintro w ((⟨e, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra_of_inv_uniformizer_mem D hπD e
    · exact Algebra.subset_adjoin ⟨ys i, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
    · exact Algebra.subset_adjoin ⟨Ws i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
  apply le_antisymm
  · intro b hb
    have hb' : (⟨b, hb⟩ : B) ∈ Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) := by rw [hgen]; trivial
    have key : ∀ b' : B, b' ∈ Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) → (b' : K) ∈ D := by
      intro b' hb''
      induction hb'' using Subring.closure_induction with
      | mem w hw =>
        rcases hw with ⟨p, rfl⟩ | hw
        · exact hCoordSubalgLeD p.2
        · obtain ⟨z, hz, hzw⟩ := hY1 w hw
          rw [← hzw]; exact Algebra.subset_adjoin ⟨z, Or.inr hz, rfl⟩
      | zero => exact zero_mem _
      | one => exact one_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | neg a _ ha => exact neg_mem ha
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact key _ hb'
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨w, (((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hw), rfl⟩
    · rw [Set.mem_singleton_iff.1 hw, hπi, ← map_inv₀]
      exact hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, rfl⟩)))
    · exact hle (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    · obtain ⟨b, -, hb⟩ := hY2 w hw
      rw [← hb]; exact b.2

theorem exists_eq_div_of_mem_adjoin_chartGenerators (C₁ : Subalgebra kk L.formField) (hfr : ∀ y ∈ L.familyConstants, ∃ a ∈ C₁, ∃ b ∈ C₁, b ≠ 0 ∧ y = a / b) (πi : L.formField) (hπi : πi ∈ C₁)
    (Ys : Finset L.formField) {w : L.formField} (hw : w ∈ Algebra.adjoin kk (L.subfieldIntegers ∪ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartGenerators L ys Ws πi Ys : Set L.formField))) :
    ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys, ∃ f ∈ C₁, f ≠ 0 ∧ w = a / f := by
  have hCA : C₁ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys := fun z hz => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hz)))
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_chartGenerators] at hw
  induction hw using Algebra.adjoin_induction with
  | mem v hv =>
    rcases hv with hv | (((hv | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hv)
    · obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfr v (L.mem_constants_of_mem_subfieldIntegers hv)
      exact ⟨a, hCA ha, b, hb, hb0, hab⟩
    · rw [Set.mem_singleton_iff.1 hv]
      exact ⟨πi, hCA hπi, 1, one_mem _, one_ne_zero, by rw [div_one]⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))), 1, one_mem _, one_ne_zero, by rw [div_one]⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)), 1, one_mem _, one_ne_zero, by rw [div_one]⟩
    · exact ⟨v, Algebra.subset_adjoin (Or.inr hv), 1, one_mem _, one_ne_zero, by rw [div_one]⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, 1, one_mem _, one_ne_zero, by rw [div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, hu0, rfl⟩ := hx
    obtain ⟨b, hb, v, hv, hv0, rfl⟩ := hy
    refine ⟨a * v + b * u, add_mem (mul_mem ha (hCA hv)) (mul_mem hb (hCA hu)), u * v, mul_mem hu hv, mul_ne_zero hu0 hv0, ?_⟩
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, hu0, rfl⟩ := hx
    obtain ⟨b, hb, v, hv, hv0, rfl⟩ := hy
    refine ⟨a * b, mul_mem ha hb, u * v, mul_mem hu hv, mul_ne_zero hu0 hv0, ?_⟩
    field_simp

theorem mem_spec_of_mem_spec_localization {A2 Bs C₁ S₁ : Subalgebra kk L.formField} (hCA : C₁ ≤ A2) (hAB : A2 ≤ Bs) (hinv : ∀ f ∈ C₁, f⁻¹ ∈ Bs)
    (hloc : ∀ w ∈ Bs, ∃ a ∈ A2, ∃ f ∈ C₁, f ≠ 0 ∧ w = a / f) (hS : S₁ ∈ Desingularization.LogRegularModels.spec Bs) : S₁ ∈ Desingularization.LogRegularModels.spec A2 := by
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨hl, hBS, hfr⟩ := hB0.spec_iff.1 hS
  refine hB0.spec_iff.2 ⟨hl, hAB.trans hBS, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hUb, rfl⟩ := hfr x hx
  obtain ⟨a', ha', f, hf, hf0, rfl⟩ := hloc a ha
  obtain ⟨b', hb', f', hf', hf'0, rfl⟩ := hloc b hb
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    exact hUb.2.1 (by rw [zero_div])
  refine ⟨a' * f', mul_mem ha' (hCA hf'), b' * f, mul_mem hb' (hCA hf), ⟨hBS (hAB (mul_mem hb' (hCA hf))), mul_ne_zero hb'0 hf0, ?_⟩, ?_⟩
  · have : (b' * f)⁻¹ = (b' / f')⁻¹ * f'⁻¹ * f⁻¹ := by field_simp
    rw [this]
    exact mul_mem (mul_mem hUb.2.2 (hBS (hinv f' hf'))) (hBS (hinv f hf))
  · field_simp

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
