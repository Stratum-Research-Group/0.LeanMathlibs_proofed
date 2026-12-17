import Desingularization.SemistableReduction.SncBlowups.LogRegularNormalCrossings
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

theorem card_le_of_linearIndependent_mem_span {n r : ℕ} (b : Fin n → ℝ) (e : Fin r → ℝ) (hli : LinearIndependent ℚ b)
    (hsub : ∀ l, b l ∈ Submodule.span ℚ (Set.range e)) : n ≤ r := by
  classical
  have h := linearIndependent_le_span_aux' b hli (Set.range e) (by
    rintro _ ⟨l, rfl⟩
    exact hsub l)
  have h3 := Fintype.card_range_le e
  simp only [Fintype.card_fin] at h h3
  exact h.trans h3

theorem toFun_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {z : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hz : z.HasCenter R)
    {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : z.v u = 1 := by
  have h := hz.2 u hu.1
  rcases h.1.lt_or_eq with h' | h'
  · exact absurd hu (h.2.1 h')
  · exact h'

theorem toFun_prod_pow_and_prod_pow_mem {K : Type u} [Field K] [Algebra k K] (z : Desingularization.LogRegularModels.SeminormPoint k K) {r : ℕ} (e : Fin r → K) (a : Fin r → ℕ)
    (he : ∀ i, e i ∈ z.R) : z.v (∏ i, e i ^ a i) = ∏ i, z.v (e i) ^ a i ∧ (∏ i, e i ^ a i) ∈ z.R := by
  classical
  have key : ∀ s : Finset (Fin r), z.v (∏ i ∈ s, e i ^ a i) = ∏ i ∈ s, z.v (e i) ^ a i ∧
      (∏ i ∈ s, e i ^ a i) ∈ z.R := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [z.one]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hp : ∀ m : ℕ, z.v (e j ^ m) = z.v (e j) ^ m ∧ e j ^ m ∈ z.R := by
        intro m
        induction m with
        | zero => simp [z.one]
        | succ m ihm =>
          rw [pow_succ, pow_succ, z.mul _ ihm.2 _ (he j), ihm.1]
          exact ⟨rfl, z.R.mul_mem ihm.2 (he j)⟩
      rw [z.mul _ (hp (a j)).2 _ ih.2, (hp (a j)).1, ih.1]
      exact ⟨rfl, z.R.mul_mem (hp (a j)).2 ih.2⟩
  simpa using key Finset.univ

theorem card_le_latticeRank_of_linearIndependent_log (hS : SncLogCoordProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (he : IsEssentiallyFiniteType R) (hc : IsSncLogCoord C) (z : Desingularization.LogRegularModels.SeminormPoint k K) (hz : z.HasCenter R) {n : ℕ} (m : Fin n → K)
    (hm : ∀ l, m l ∈ R ∧ m l ≠ 0 ∧ πR ⊆ Desingularization.LogRegularModels.radical R {m l})
    (hli : LinearIndependent ℚ fun l => Real.log (z.v (m l))) : n ≤ C.r := by
  refine card_le_of_linearIndependent_mem_span _ (fun i => Real.log (z.v (C.e i))) hli fun l => ?_
  obtain ⟨a, ha⟩ := hS.mono C he hc (m l) (hm l).1 (hm l).2.1 (hm l).2.2
  have heR : ∀ i, (C.e i : K) ∈ z.R := fun i => hz.1 ((hS.mem C he hc).1 i).1
  obtain ⟨hv, hPz⟩ := toFun_prod_pow_and_prod_pow_mem z (fun i => (C.e i : K)) a heR
  have hP0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (C.e i).ne_zero
  have hmeq : m l = (m l / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by
    rw [div_mul_cancel₀ _ hP0]
  have hu1 := toFun_eq_one_of_isUnitIn hz ha
  have hval : z.v (m l) = ∏ i, z.v (C.e i) ^ a i := by
    rw [hmeq, z.mul _ (hz.1 ha.1) _ hPz, hu1, one_mul, hv]
  rw [hval]
  by_cases h0 : ∀ i, z.v (C.e i) ^ a i ≠ 0
  · rw [Real.log_prod (fun i _ => h0 i)]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Real.log_pow, ← nsmul_eq_mul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (f := fun i => Real.log (z.v (C.e i : K))) i)) _
  · obtain ⟨i, hi⟩ := not_forall_not.mp (fun h => h0 fun i hi => h i hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, Real.log_zero]
    exact Submodule.zero_mem _

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
