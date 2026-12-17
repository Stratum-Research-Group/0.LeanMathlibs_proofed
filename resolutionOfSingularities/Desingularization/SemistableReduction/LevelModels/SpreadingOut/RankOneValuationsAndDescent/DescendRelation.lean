import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CompositumFG
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_le_subfield_eq_of_descend_relation (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) (h : L.E ≤ L'.E)
    (hld : ∀ (n : ℕ) (f : Fin n → L.compositum L') (c : Fin n → g.Eb),
      ∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i) = 0 → (∃ i, c i ≠ 0) →
      ∃ e : Fin n → g.Eb, (∀ i, e i ∈ L'.E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i) = 0) :
    ∃ L'' : FunctionFieldForm g K, L''.E = L'.E ∧ L ≤ L'' := by
  letI := (L.baseFieldToCompositum L').toAlgebra
  have hc : ∀ c : kk, (L.compositum L').subtype (algebraMap kk (L.compositum L') c) = algebraMap g.Eb K (algebraMap kk g.Eb c) :=
    fun c => L.compat c
  have hb : ∀ x ∈ L'.E, ∃ y : L.compositum L', (L.compositum L').subtype y = algebraMap g.Eb K x :=
    fun x hx => ⟨⟨_, L.algebraMap_mem_compositum L' x hx⟩, rfl⟩
  refine ⟨{ toDiscretelyValuedSubfield := L', formField := L.compositum L', incl := (L.compositum L').subtype, compat := hc, base := hb, fg := L.compositum_fg L', ld := hld, gen := L.exists_eq_sum_algebraMap_mul_compositum L' }, rfl, ?_⟩
  exact L.prod_fieldRange_le L' h _ (by rintro _ ⟨y, rfl⟩; exact L.embedding_mem_compositum L' y)

end Desingularization.SemistableReduction.LevelSubrings
