import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SubfieldCoefficientRelations
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_eq_formUniformizer_mul_of_eq_sum (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ (BL : Set L.formField)) (x : L.formField)
    (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → L.formField) (hc : ∀ i, g.vE (c i) < 1) (hb : ∀ i, b i ∈ BL)
    (h : L.incl x = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i)) : ∃ y ∈ BL, x = L.formUniformizer * y := by
  have hrel : ∑ i : Fin (n + 1), algebraMap g.Eb K ((Fin.cons 1 (fun i => - c i) : Fin (n + 1) → g.Eb) i) *
      L.incl ((Fin.cons x b : Fin (n + 1) → L.formField) i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [h]; ring
  obtain ⟨ε, hε, hsum⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_subfield_coeffs_sum_eq_zero_of_sum_eq_zero L (n + 1) _ _ (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.cons_succ, Valuation.map_neg]; exact (hc i).le) hrel
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ] at hsum
  have h0 := hε 0
  simp only [Fin.cons_zero] at h0
  have hv0 : g.vE (ε 0) = 1 := by
    have : ε 0 = 1 + (ε 0 - 1) := by ring
    rw [this]; exact Valuation.map_one_add_of_lt _ h0.2.2
  have hε0 : ε 0 ≠ 0 := by
    intro h'; rw [h', map_zero] at hv0; exact zero_ne_one hv0
  have hs : ∀ i : Fin n, ∃ d ∈ L.E, g.vE d ≤ 1 ∧ ε i.succ = L.ϖ * d := by
    intro i
    have hi := hε i.succ
    simp only [Fin.cons_succ] at hi
    refine L.unif _ hi.1 ?_
    have : ε i.succ = (ε i.succ - - c i) + - c i := by ring
    rw [this]
    exact Valuation.map_add_lt _ hi.2.2 (by rw [Valuation.map_neg]; exact hc i)
  choose d hdE hd1 hd using hs
  have hpre : ∀ i : Fin n, ∃ δ : L.formField, L.incl δ = algebraMap g.Eb K (d i) := fun i => L.base _ (hdE i)
  choose δ hδ using hpre
  obtain ⟨u, hu⟩ := L.base (ε 0)⁻¹ (inv_mem h0.1)
  have huB : u ∈ BL := hO ⟨(ε 0)⁻¹, inv_mem h0.1, by rw [map_inv₀, hv0, inv_one], hu⟩
  have hδB : ∀ i, δ i ∈ BL := fun i => hO ⟨d i, hdE i, hd1 i, hδ i⟩
  refine ⟨- u * ∑ i, δ i * b i, mul_mem (neg_mem huB) (sum_mem fun i _ => mul_mem (hδB i) (hb i)), ?_⟩
  apply L.incl.injective
  have hp : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  rw [map_mul, map_mul, map_neg, hp, hu, map_sum]
  simp only [map_mul, hδ]
  have hne : algebraMap g.Eb K (ε 0) ≠ 0 := fun h' => hε0 ((map_eq_zero _).1 h')
  have hsum2 : ∑ i : Fin n, algebraMap g.Eb K (ε i.succ) * L.incl (b i) =
      algebraMap g.Eb K L.ϖ * ∑ i, algebraMap g.Eb K (d i) * L.incl (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd i, map_mul]; ring
  rw [hsum2] at hsum
  rw [map_inv₀]
  field_simp
  linear_combination hsum

theorem exists_sum_repr_of_mem_baseChangeSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (z : K) (hz : z ∈ L.baseChangeSubalgebra BL) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → L.formField), (∀ i, g.vE (c i) ≤ 1 ∧ b i ∈ BL) ∧
      z = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i) := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin g.vE.integer (L.incl '' (BL : Set L.formField))) := hz
  rw [Algebra.adjoin_eq_span] at h1
  have hcl : (Submonoid.closure (L.incl '' (BL : Set L.formField)) : Set K) = L.incl '' (BL : Set L.formField) := by
    have : L.incl '' (BL : Set L.formField) = ((BL.toSubsemiring.toSubmonoid.map (L.incl : L.formField →* K) : Submonoid K) : Set K) := rfl
    rw [this, Submonoid.closure_eq]
  rw [hcl, Submodule.mem_span_image_iff_exists_fun] at h1
  obtain ⟨t, ht, c, hsum⟩ := h1
  refine ⟨t.card, fun i => (c (t.equivFin.symm i) : g.Eb), fun i => (t.equivFin.symm i : L.formField),
    fun i => ⟨(c (t.equivFin.symm i)).2, ht (t.equivFin.symm i).2⟩, ?_⟩
  rw [← hsum, ← Equiv.sum_comp t.equivFin.symm]
  exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
