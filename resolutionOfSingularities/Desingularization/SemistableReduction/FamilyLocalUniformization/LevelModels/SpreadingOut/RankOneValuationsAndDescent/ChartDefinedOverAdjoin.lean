import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_of_embedding_mem_baseChangeSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (D : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ (D : Set L.formField)) (x : L.formField)
    (hx : L.incl x ∈ L.baseChangeSubalgebra D) : x ∈ D := by
  obtain ⟨n, c, b, hcb, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L D _ hx
  have hrel : ∑ i : Fin (n + 1), algebraMap g.Eb K ((Fin.cons 1 (fun i => - c i) : Fin (n + 1) → g.Eb) i) *
      L.incl ((Fin.cons x b : Fin (n + 1) → L.formField) i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [h]; ring
  obtain ⟨ε, hε, hsum⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_subfield_coeffs_sum_eq_zero_of_sum_eq_zero L (n + 1) _ _ (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.cons_succ, Valuation.map_neg]; exact (hcb i).1) hrel
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ] at hsum
  have h0 := hε 0
  simp only [Fin.cons_zero] at h0
  have hv0 : g.vE (ε 0) = 1 := by
    have : ε 0 = 1 + (ε 0 - 1) := by ring
    rw [this]; exact Valuation.map_one_add_of_lt _ h0.2.2
  have hε0 : ε 0 ≠ 0 := by
    intro h'; rw [h', map_zero] at hv0; exact zero_ne_one hv0
  have hpre : ∀ i : Fin n, ∃ δ : L.formField, L.incl δ = algebraMap g.Eb K (ε i.succ) :=
    fun i => L.base _ (hε i.succ).1
  choose δ hδ using hpre
  obtain ⟨u, hu⟩ := L.base (ε 0)⁻¹ (inv_mem h0.1)
  have huD : u ∈ D := hO ⟨(ε 0)⁻¹, inv_mem h0.1, by rw [map_inv₀, hv0, inv_one], hu⟩
  have hδD : ∀ i, δ i ∈ D := fun i => hO ⟨ε i.succ, (hε i.succ).1, (hε i.succ).2.1, hδ i⟩
  have hxe : x = - u * ∑ i, δ i * b i := by
    apply L.incl.injective
    rw [map_mul, map_neg, hu, map_sum]
    simp only [map_mul, hδ]
    have hne : algebraMap g.Eb K (ε 0) ≠ 0 := fun h' => hε0 ((map_eq_zero _).1 h')
    rw [map_inv₀]
    field_simp
    linear_combination hsum
  rw [hxe]
  exact mul_mem (neg_mem huD) (sum_mem fun i _ => mul_mem (hδD i) (hcb i).2)

theorem subfieldIntegers_subset_comapSubalgebra_of_subalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) : L.subfieldIntegers ⊆ (L.comapSubalgebra A : Set L.formField) := by
  rintro y ⟨x, -, h1, hy⟩
  show L.incl y ∈ A
  rw [hy]; exact A.algebraMap_mem (⟨x, h1⟩ : g.vE.integer)
end

theorem adjoin_finset_chart_definedOver : _root_.Desingularization.SemistableReduction.LevelSubrings.AdjoinFinsetChartDefinedOver.{u} := by
  intro kk _ g K _ _ L s
  have hs : ∀ x ∈ s, x ∈ L.comapSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField))) := fun x hx =>
    Algebra.subset_adjoin (s := L.incl '' (s : Set L.formField)) ⟨x, hx, rfl⟩
  constructor
  · show _ = L.baseChangeSubalgebra _
    apply le_antisymm
    · refine Algebra.adjoin_mono (Set.image_mono fun x hx => hs x hx)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
  · apply le_antisymm
    · intro x hx
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_embedding_mem_baseChangeSubalgebra L _ (fun y hy => Algebra.subset_adjoin (Or.inl hy)) x ?_
      have hle : Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField)) ≤
          L.baseChangeSubalgebra (Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField))) :=
        Algebra.adjoin_mono (Set.image_mono fun y hy => Algebra.subset_adjoin (Or.inr hy))
      exact hle hx
    · refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L _ hy
      · exact hs y hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
