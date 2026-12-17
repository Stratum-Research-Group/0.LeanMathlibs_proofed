import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) : Subfield K :=
  Subfield.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb))

theorem FunctionFieldForm.embedding_mem_compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) (y : L.formField) : L.incl y ∈ L.compositum L' :=
  Subfield.subset_closure (Or.inl ⟨y, rfl⟩)

theorem FunctionFieldForm.algebraMap_mem_compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) (x : g.Eb) (hx : x ∈ L'.E) :
    algebraMap g.Eb K x ∈ L.compositum L' :=
  Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩)

noncomputable def FunctionFieldForm.baseFieldToCompositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) : kk →+* L.compositum L' :=
  (L.incl.comp (algebraMap kk L.formField)).codRestrict (L.compositum L') (fun c => L.embedding_mem_compositum L' _)

theorem FunctionFieldForm.exists_eq_sum_algebraMap_mul_compositum (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) (x : K) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.compositum L'), x = ∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i) := by
  obtain ⟨n, c, f, hx⟩ := L.gen x
  exact ⟨n, c, fun i => ⟨L.incl (f i), L.embedding_mem_compositum L' _⟩, hx⟩

theorem FunctionFieldForm.prod_fieldRange_le (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) (h : L.E ≤ L'.E) (F : Subfield K)
    (hF : L.incl.fieldRange ≤ F) : (L.E, L.incl.fieldRange) ≤ (L'.E, F.subtype.fieldRange) := by
  refine ⟨h, ?_⟩
  intro x hx
  exact ⟨⟨x, hF hx⟩, rfl⟩

end Desingularization.SemistableReduction.LevelSubrings
