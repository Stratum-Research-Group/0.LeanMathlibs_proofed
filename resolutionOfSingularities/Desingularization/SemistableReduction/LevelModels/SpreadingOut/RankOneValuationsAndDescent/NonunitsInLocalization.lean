import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.QuotientByUniformizerPower
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_nonunitsIn_localizationAt_of_mul_eq {A : Subalgebra g.vE.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) {a b : A} (hb : b ∉ P) (ha : a ∈ P) (h : x * b = a) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
  refine ⟨hx, fun ⟨_, hx0, hi⟩ => ?_⟩
  obtain ⟨a'', b'', hb'', h''⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hP hi
  have key : a * a'' = b * b'' := Subtype.ext (by
    push_cast; rw [← h, ← h'']; field_simp)
  exact (hP.mem_or_mem (key ▸ P.mul_mem_right a'' ha)).elim hb hb''

theorem exists_mul_eq_mem_of_mem_nonunitsIn_localizationAt {A : Subalgebra g.vE.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) : ∃ a b : A, b ∉ P ∧ a ∈ P ∧ x * b = a := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hP hx.1
  refine ⟨a, b, hb, ?_, h⟩
  by_contra ha
  apply hx.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by rw [show a = 0 from Subtype.ext (by rw [← h]; simp)]; exact P.zero_mem)
  refine ⟨hx.1, hx0, ?_⟩
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have hinv : x⁻¹ = (b : K) * (a : K)⁻¹ := by rw [← h]; field_simp
  rw [hinv]
  exact Subalgebra.mul_mem _ (mem_localizationAt_of_mem_subalgebra P b.2) (inv_mem_localizationAt_of_not_mem_ideal ha)

theorem add_mem_nonunitsIn_localizationAt {A : Subalgebra g.vE.integer K} {P : Ideal A} (hP : P.IsPrime) {x y : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P)) :
    x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
  obtain ⟨a, b, hb, ha, h⟩ := exists_mul_eq_mem_of_mem_nonunitsIn_localizationAt hP hx
  obtain ⟨a', b', hb', ha', h'⟩ := exists_mul_eq_mem_of_mem_nonunitsIn_localizationAt hP hy
  refine mem_nonunitsIn_localizationAt_of_mul_eq hP (Subalgebra.add_mem _ hx.1 hy.1) (a := a * b' + a' * b) (b := b * b')
    (fun hm => (hP.mem_or_mem hm).elim hb hb')
    (P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha')) ?_
  push_cast; rw [← h, ← h']; ring

theorem mul_mem_nonunitsIn (R : Subalgebra g.vE.integer K) {a b : K} (ha : a ∈ R) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    a * b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have e : a * (a * b)⁻¹ = b⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [← e]; exact R.mul_mem ha hi

theorem FunctionFieldForm.fieldRange_embedding_le_of_le {L L' : FunctionFieldForm g K} (h : L ≤ L') : L.incl.fieldRange ≤ L'.incl.fieldRange :=
  (show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).2

theorem FunctionFieldForm.exists_embedding_eq_of_le {L L' : FunctionFieldForm g K} (h : L ≤ L') (y : L.formField) : ∃ y' : L'.formField, L'.incl y' = L.incl y :=
  RingHom.mem_fieldRange.1 (FunctionFieldForm.fieldRange_embedding_le_of_le h (RingHom.mem_fieldRange.2 ⟨y, rfl⟩))

theorem FunctionFieldForm.baseChangeSubalgebra_le_of_le {L L' : FunctionFieldForm g K} (h : L ≤ L') (S : Subalgebra kk L.formField) (R : Subalgebra g.vE.integer K)
    (hSR : ∀ y ∈ S, L.incl y ∈ R) : L.baseChangeSubalgebra S ≤ L'.baseChangeSubalgebra (L'.comapSubalgebra R) := Algebra.adjoin_le (by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨y', hy'⟩ := FunctionFieldForm.exists_embedding_eq_of_le h y
  exact Algebra.subset_adjoin ⟨y', show L'.incl y' ∈ R by rw [hy']; exact hSR y hy, hy'⟩)

theorem FunctionFieldForm.baseChangeSubalgebra_comapSubalgebra_le (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.baseChangeSubalgebra (L.comapSubalgebra R) ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)

theorem FunctionFieldForm.mem_extendedMaximalIdeal_of_memMaximalIdealBaseChange (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) (h : L.MemMaximalIdealBaseChange S x) :
    (⟨x, hx⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S := by
  obtain ⟨n, c, t, h1, h2, h3, hxe⟩ := h
  have e : (⟨x, hx⟩ : L.baseChangeSubalgebra S) = ∑ i, (⟨algebraMap g.Eb K (c i), L.algebraMap_mem_baseChangeSubalgebra S (h1 i)⟩ : L.baseChangeSubalgebra S) *
      ⟨L.incl (t i), L.embedding_mem_baseChangeSubalgebra S (h2 i)⟩ := Subtype.ext (by push_cast; exact hxe)
  rw [e]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases h3 i with hn | hlt
  · exact Ideal.mul_mem_left _ _ (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hn)
  · exact Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaximalIdeal S hlt)
end

end Desingularization.SemistableReduction.LevelSubrings
