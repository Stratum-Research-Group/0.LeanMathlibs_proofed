import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EquationalFlatness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalReducedLevelForm
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIntegral_of_subalgebra_le {F : Type u} [Field F] [Algebra kk F] {S T : Subalgebra kk F} (h : S ≤ T) {x : F} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem exists_eq_div_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A)
    (hF : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (x : L.formField) :
    ∃ a ∈ L.comapSubalgebra A, ∃ b ∈ L.comapSubalgebra A, b ≠ 0 ∧ x = a / b := by
  by_cases hx0 : x = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hx0]; simp⟩
  obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hF (L.incl x)
  have ha' : a ∈ L.baseChangeSubalgebra (L.comapSubalgebra A) := hch ▸ ha
  have hb' : b ∈ L.baseChangeSubalgebra (L.comapSubalgebra A) := hch ▸ hb
  obtain ⟨n', d, w, hdw, had⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L _ a ha'
  obtain ⟨n, c, u, hcu, hbc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L _ b hb'
  have hix : L.incl x ≠ 0 := by simpa using hx0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_div] at hxab; exact hix hxab
  have hab : a = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p * x) := by
    have : a = b * L.incl x := by rw [hxab]; field_simp
    rw [this, hbc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
  obtain ⟨m, e, U, _, haU, hU1, hU2⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_common_combination_of_sum_eq_sum Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm L c (fun p => (hcu p).1) (fun p => u p * x) d
    (fun q => (hdw q).1) w a hab had
  have hex : ∃ j, U j ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply ha0
    rw [haU]
    exact Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero]
  obtain ⟨j, hj⟩ := hex
  obtain ⟨β, hβ, hUβ⟩ := hU1 j
  obtain ⟨γ, hγ, hUγ⟩ := hU2 j
  have hO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A
  have h1 : U j = (∑ p, β p * u p) * x := by
    rw [hUβ, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
  have hden : (∑ p, β p * u p) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact hj h1
  refine ⟨U j, ?_, ∑ p, β p * u p, ?_, hden, ?_⟩
  · rw [hUγ]; exact Subalgebra.sum_mem _ fun q _ => mul_mem (hO (hγ q)) (hdw q).2
  · exact Subalgebra.sum_mem _ fun p _ => mul_mem (hO (hβ p)) (hcu p).2
  · rw [h1]; field_simp

theorem exists_eq_div_coordinateRing_of_mem_adjoin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : L.PointedAffineCurve) (s : Set L.formField) {x : L.formField} (hx : x ∈ Algebra.adjoin kk (L.subfieldIntegers ∪ s)) :
    ∃ a ∈ c.Oc ⊔ Algebra.adjoin kk s, ∃ u ∈ c.Oc, u ≠ 0 ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u := by
  have h1 : c.Oc ≤ c.Oc ⊔ Algebra.adjoin kk s := le_sup_left
  have hone : ((1 : L.formField))⁻¹ ∈ L.subfieldIntegers := by rw [inv_one]; exact L.one_mem_subfieldIntegers
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, u, hu, hu0, hui, hxa⟩ := c.frac x hx
      exact ⟨a, h1 ha, u, hu, hu0, hui, hxa⟩
    · exact ⟨x, (le_sup_right : Algebra.adjoin kk s ≤ _) (Algebra.subset_adjoin hx), 1, one_mem _, one_ne_zero, hone, by rw [div_one]⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, 1, one_mem _, one_ne_zero, hone, by rw [div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, hu0, hui, rfl⟩ := hx
    obtain ⟨b, hb, w, hw, hw0, hwi, rfl⟩ := hy
    refine ⟨a * w + b * u, add_mem (mul_mem ha (h1 hw)) (mul_mem hb (h1 hu)), u * w, mul_mem hu hw, mul_ne_zero hu0 hw0, ?_, ?_⟩
    · rw [mul_inv]; exact L.mul_mem_subfieldIntegers hui hwi
    · field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, hu0, hui, rfl⟩ := hx
    obtain ⟨b, hb, w, hw, hw0, hwi, rfl⟩ := hy
    refine ⟨a * b, mul_mem ha hb, u * w, mul_mem hu hw, mul_ne_zero hu0 hw0, ?_, ?_⟩
    · rw [mul_inv]; exact L.mul_mem_subfieldIntegers hui hwi
    · field_simp
end

theorem existsModelChartOverCurve : Desingularization.SemistableReduction.LevelSubrings.ExistsModelChartOverCurve.{u} := by
  intro kk _ _ g K _ _ L c A hA hch
  obtain ⟨s, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_eq_adjoin_image_embedding L A hA.1 hch
  have hl1 : L.comapSubalgebra A = Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField)) := by
    conv_lhs => rw [hs]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s).2
  set adjoinedChart : Subalgebra kk L.formField := c.Oc ⊔ Algebra.adjoin kk (s : Set L.formField) with hA0
  have hO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A
  have hA0le : adjoinedChart ≤ L.comapSubalgebra A := by
    refine sup_le (fun x hx => hO (c.le hx)) ?_
    rw [hl1]; exact Algebra.adjoin_mono Set.subset_union_right
  have hfg : adjoinedChart.FG := c.fg.sup ⟨s, rfl⟩
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField adjoinedChart := by
    intro x
    obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_comapSubalgebra L hch hA.2.1 x
    rw [hl1] at hα hβ
    obtain ⟨a, ha, u, hu, hu0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hα
    obtain ⟨b, hb, w, hw, hw0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hβ
    have hb0 : b ≠ 0 := by rintro rfl; simp at hβ0
    refine ⟨a * w, mul_mem ha (le_sup_left (a := c.Oc) hw), b * u, mul_mem hb (le_sup_left (a := c.Oc) hu), mul_ne_zero hb0 hu0, ?_⟩
    field_simp
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk hfg hfrac).1
  have hA0N : adjoinedChart ≤ Desingularization.LogRegularModels.normalization adjoinedChart := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral adjoinedChart x from isIntegral_algebraMap (R := adjoinedChart) (x := ⟨x, hx⟩))
  have hNle : Desingularization.LogRegularModels.normalization adjoinedChart ≤ L.comapSubalgebra A := by
    refine Algebra.adjoin_le fun x hx => ?_
    exact (Desingularization.SemistableReduction.LevelSubrings.normalChart_hasNormalReducedLevelForm kk g K L A hch hA.2.2).1 x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_subalgebra_le hA0le hx)
  refine ⟨Desingularization.LogRegularModels.normalization adjoinedChart, hN, le_trans le_sup_left hA0N, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [hl1] at hx
    obtain ⟨a, ha, u, hu, _, hui, hxa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hx
    exact ⟨a, hA0N ha, u, hA0N (le_sup_left (a := c.Oc) hu), c.le hu, hui, hxa⟩
  · rintro ⟨a, ha, u, _, _, hui, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hNle ha) (hO hui)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
