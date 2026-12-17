import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def levelSubringWithIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (E' : IntermediateField kk g.Eb) : Subring K :=
  Subring.closure (L.incl '' (BL : Set L.formField) ∪ {z | ∃ c ∈ E', g.vE c ≤ 1 ∧ z = algebraMap g.Eb K c})

theorem embedding_mem_levelSubringWithIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (E' : IntermediateField kk g.Eb) {b : L.formField} (hb : b ∈ BL) :
    L.incl b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E' := Subring.subset_closure (Or.inl ⟨b, hb, rfl⟩)

theorem algebraMap_mem_levelSubringWithIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (E' : IntermediateField kk g.Eb) {c : g.Eb} (hc : c ∈ E')
    (h1 : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E' := Subring.subset_closure (Or.inr ⟨c, hc, h1, rfl⟩)

theorem levelSubringWithIntegers_mono (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) {E' E'' : IntermediateField kk g.Eb} (h : E' ≤ E'') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E' ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E'' := by
  refine Subring.closure_mono (Set.union_subset_union_right _ ?_)
  rintro z ⟨c, hc, h1, rfl⟩
  exact ⟨c, h hc, h1, rfl⟩

theorem mem_baseChangeSubalgebra_of_mem_levelSubring (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (E' : IntermediateField kk g.Eb) {z : K}
    (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E') : z ∈ L.baseChangeSubalgebra BL := by
  have : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL E' ≤ (L.baseChangeSubalgebra BL).toSubring := by
    refine (Subring.closure_le).2 ?_
    rintro z (hz | ⟨c, -, h1, rfl⟩)
    · exact Algebra.subset_adjoin hz
    · exact (L.baseChangeSubalgebra BL).algebraMap_mem (⟨c, h1⟩ : g.vE.integer)
  exact this hz

theorem exists_eq_add_uniformizer_mul (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {z : K} (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E) :
    ∃ b₀ ∈ BL, ∃ z' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E, z = L.incl b₀ + algebraMap g.Eb K L'.ϖ * z' := by
  have hϖ : algebraMap g.Eb K L'.ϖ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L BL L'.E L'.mem L'.lt.le
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers at hz
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨c, hc, h1, rfl⟩
    · exact ⟨b, hb, 0, zero_mem _, by simp⟩
    · obtain ⟨κ, hκ⟩ := g.res c h1
      obtain ⟨d, hdE, hd1, hd⟩ := L'.unif _ (sub_mem hc (L'.E.algebraMap_mem κ)) hκ
      refine ⟨algebraMap kk L.formField κ, BL.algebraMap_mem κ, algebraMap g.Eb K d, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L BL L'.E hdE hd1, ?_⟩
      rw [L.compat, ← map_mul, ← hd, ← map_add]; congr 1; ring
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, x', hx', rfl⟩ := hx
    obtain ⟨b', hb', y', hy', rfl⟩ := hy
    exact ⟨b + b', add_mem hb hb', x' + y', add_mem hx' hy', by rw [map_add]; ring⟩
  | neg x _ hx =>
    obtain ⟨b, hb, x', hx', rfl⟩ := hx
    exact ⟨-b, neg_mem hb, -x', neg_mem hx', by rw [map_neg]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, x', hx', rfl⟩ := hx
    obtain ⟨b', hb', y', hy', rfl⟩ := hy
    refine ⟨b * b', mul_mem hb hb', L.incl b * y' + x' * L.incl b' + algebraMap g.Eb K L'.ϖ * x' * y', ?_, by
      rw [map_mul]; ring⟩
    exact add_mem (add_mem (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_levelSubringWithIntegers L BL _ hb) hy') (mul_mem hx' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_levelSubringWithIntegers L BL _ hb')))
      (mul_mem (mul_mem hϖ hx') hy')

theorem exists_eq_uniformizer_mul_of_pow_eq_uniformizer_mul (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ (BL : Set L.formField)) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g)
    (hLL : L.E ≤ L'.E)
    (hred : ∀ x ∈ BL, ∀ m : ℕ, 0 < m → (∃ y ∈ BL, x ^ m = L.formUniformizer * y) → ∃ y ∈ BL, x = L.formUniformizer * y)
    {y : K} (hy : y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E) (m : ℕ) (hm : 0 < m) {z : K} (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E)
    (hyz : y ^ m = algebraMap g.Eb K L'.ϖ * z) : ∃ z' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E, y = algebraMap g.Eb K L'.ϖ * z' := by
  obtain ⟨b₀, hb₀, y', hy', hyy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_add_uniformizer_mul L BL L' hy
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (⟨y, hy⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E) ⟨L.incl b₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_levelSubringWithIntegers L BL _ hb₀⟩ m
  have hq' : y ^ m - L.incl b₀ ^ m = (y - L.incl b₀) * (q : K) :=
    congrArg (fun t : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E => (t : K)) hq
  have hw : L.incl (b₀ ^ m) = algebraMap g.Eb K L'.ϖ * (z - y' * q) := by
    rw [map_pow]
    have : y - L.incl b₀ = algebraMap g.Eb K L'.ϖ * y' := by rw [hyy]; ring
    rw [this, hyz] at hq'
    linear_combination -hq'
  obtain ⟨n, c, b, hcb, hsum⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L BL _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_baseChangeSubalgebra_of_mem_levelSubring L BL L'.E (sub_mem hz (mul_mem hy' q.2)))
  obtain ⟨y₁, hy₁, hpow⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_formUniformizer_mul_of_eq_sum L BL hO (b₀ ^ m) n (fun i => L'.ϖ * c i) b
    (fun i => by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hcb i).1) L'.lt)
    (fun i => (hcb i).2) (by
      rw [hw, hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring)
  obtain ⟨y₂, hy₂, hb⟩ := hred b₀ hb₀ m hm ⟨y₁, hy₁, hpow⟩
  obtain ⟨d, hdE, hd1, hd⟩ := L'.unif L.ϖ (hLL L.mem) L.lt
  have hp : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  refine ⟨algebraMap g.Eb K d * L.incl y₂ + y',
    add_mem (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L BL _ hdE hd1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_levelSubringWithIntegers L BL _ hy₂)) hy', ?_⟩
  rw [hyy, hb, map_mul, hp, hd, map_mul]; ring
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
