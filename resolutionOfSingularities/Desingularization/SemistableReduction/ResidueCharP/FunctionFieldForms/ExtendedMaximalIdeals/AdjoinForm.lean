import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerFormFactorization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_of_inclusion_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (D : Subalgebra L.valuation.integer L.FormField) (hO : L.integerImage ⊆ (D : Set L.FormField)) (x : L.FormField)
    (hx : L.incl x ∈ L.baseChangeSubalgebra D) : x ∈ D := by
  obtain ⟨n, c, b, hcb, h⟩ := exists_eq_sum_of_mem_baseChangeSubalgebra L D _ hx
  have hrel : ∑ i : Fin (n + 1), algebraMap g.Eb K ((Fin.cons 1 (fun i => - c i) : Fin (n + 1) → g.Eb) i) *
      L.incl ((Fin.cons x b : Fin (n + 1) → L.FormField) i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [h]; ring
  obtain ⟨ε, hε, hsum⟩ := exists_subfield_relation_close_of_relation L (n + 1) _ _ (by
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
  have hpre : ∀ i : Fin n, ∃ δ : L.FormField, L.incl δ = algebraMap g.Eb K (ε i.succ) := fun i => L.exists_inclusion_eq_algebraMap_of_mem_subfield _ (hε i.succ).1
  choose δ hδ using hpre
  obtain ⟨u, hu⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield (ε 0)⁻¹ (inv_mem h0.1)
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

end

theorem adjoinHasForm : AdjoinHasForm.{u} := by
  intro kk _ g K _ _ L s
  have hs : ∀ x ∈ s, x ∈ L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) := fun x hx =>
    Algebra.subset_adjoin (s := L.incl '' (s : Set L.FormField)) ⟨x, hx, rfl⟩
  constructor
  · show _ = L.baseChangeSubalgebra _
    apply le_antisymm
    · refine Algebra.adjoin_mono (Set.image_mono fun x hx => hs x hx)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
  · apply le_antisymm
    · intro x hx
      refine mem_of_inclusion_mem_baseChangeSubalgebra L _ (L.integerImage_subset _) x ?_
      have hle : Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) ≤
          L.baseChangeSubalgebra (Algebra.adjoin L.valuation.integer ((s : Set L.FormField))) :=
        Algebra.adjoin_mono (Set.image_mono fun y hy => Algebra.subset_adjoin hy)
      exact hle hx
    · refine Algebra.adjoin_le ?_
      intro y hy
      exact hs y hy

end Desingularization.SemistableReduction.LevelIdeals
