import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelMonoid
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.UniformizerPowValuation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_valuation_pow_eq_zpow_uniformizer (L : DiscreteSubfield g) (x : g.Eb) (hx : x ≠ 0) : ∃ N : ℕ, 0 < N ∧ ∃ n : ℤ, g.vE x ^ N = g.vE L.ϖ ^ n := by
  obtain ⟨t, ht, p, hp⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_pow_valuation_eq_uniformizer_zpow (vk := g.vE) x hx
  obtain ⟨e, he⟩ := L.exists_valuation_eq_zpow L.pim g.π_ne
  refine ⟨t, ht, e * p, ?_⟩
  rw [hp]
  show g.vE g.π ^ p = _
  rw [he, zpow_mul]

theorem zpow_finset_sum {w : ℝ≥0} (hw : w ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) : w ^ (∑ i ∈ s, f i) = ∏ i ∈ s, w ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hw, ih]

theorem mul_zpow_le_one_iff_pow_mul_zpow_le_one {w : ℝ≥0} (x : ℝ≥0) (σ : ℤ) {N : ℕ} (hN : 0 < N) : x * w ^ σ ≤ 1 ↔ x ^ N * w ^ ((N : ℤ) * σ) ≤ 1 := by
  have key : x ^ N * w ^ ((N : ℤ) * σ) = (x * w ^ σ) ^ N := by
    rw [mul_pow, mul_comm (N : ℤ) σ, zpow_mul, zpow_natCast]
  rw [key, pow_le_one_iff_of_nonneg zero_le hN.ne']

theorem isSemistableAtLevel_of_isSemistableForm {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} (h : IsSemistableForm L S) (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    IsSemistableAtLevel L S := by
  obtain ⟨C, hC⟩ := h
  have hpi : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
  have hC' : ∀ q : L.E × (Fin C.r → ℤ), q ∈ C.monoid ↔ L.valuation q.1 ≤ 1 ∧ ∀ i, L.valuation (q.1 * L.subfieldUniformizer ^ q.2 i) ≤ 1 := by
    rcases hC with h0 | h
    · exfalso
      have h1 := (C.hor h0).2 (L.subfieldUniformizer⁻¹)
      refine hv.2 ⟨hv.1, ?_, ?_⟩
      · exact fun h => hpi ((map_eq_zero (algebraMap L.E L.FormField)).1 h)
      · show (algebraMap L.E L.FormField L.subfieldUniformizer)⁻¹ ∈ S
        rw [← map_inv₀]; exact h1
    · exact h
  refine ⟨C, fun q => ?_⟩
  obtain ⟨c, a⟩ := q
  have hτ0 : ∀ s i, ∃ n : ℤ, g.vE (((C.t s i : L.Eˣ) : L.E) : g.Eb) = g.vE L.ϖ ^ n := fun s i =>
    DiscreteSubfield.exists_valuation_eq_zpow L.toDiscreteSubfieldOver ((C.t s i : L.Eˣ) : L.E).2 (fun h => (C.t s i).ne_zero (Subtype.ext h))
  choose τ hτ using hτ0
  have hw : g.vE L.ϖ ≠ 0 := by rw [Ne, map_eq_zero]; exact L.ne
  have hA : ∀ (c : g.Eb) (a : Fin C.r → ℤ) (s : Fin C.m), g.vE (c * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ a i)
      = g.vE c * g.vE L.ϖ ^ (∑ i, τ s i * a i) := by
    intro c a s
    rw [map_mul, map_prod, zpow_finset_sum hw]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hτ, zpow_mul]
  have hB : ∀ (c : g.Eb) (n : ℤ), g.vE (c * L.ϖ ^ n) = g.vE c * g.vE L.ϖ ^ n := by
    intro c n; rw [map_mul, map_zpow₀]
  have hE : ∀ (n : ℤ) (a : Fin C.r → ℤ), (∀ s, g.vE L.ϖ ^ n * g.vE L.ϖ ^ (∑ i, τ s i * a i) ≤ 1) ↔
      g.vE L.ϖ ^ n ≤ 1 ∧ ∀ i, g.vE L.ϖ ^ n * g.vE L.ϖ ^ a i ≤ 1 := by
    intro n a
    have hz : ∀ (x : L.E) (n : ℤ), ((x ^ n : L.E) : g.Eb) = (x : g.Eb) ^ n := fun x n => map_zpow₀ L.E.subtype x n
    have h1 := hC' (L.subfieldUniformizer ^ n, a)
    have h2 : (L.subfieldUniformizer ^ n, a) ∈ C.monoid ↔ ∀ s, g.vE (L.ϖ ^ n * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ a i) ≤ 1 := by
      show (∀ s, L.valuation (L.subfieldUniformizer ^ n * ((∏ i, C.t s i ^ a i : L.Eˣ) : L.E)) ≤ 1) ↔ _
      refine forall_congr' fun s => ?_
      have e : (((L.subfieldUniformizer ^ n * ((∏ i, C.t s i ^ a i : L.Eˣ) : L.E) : L.E)) : g.Eb) = L.ϖ ^ n * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ a i := by
        simp [Units.coe_prod, Units.val_zpow_eq_zpow_val, hz, DiscreteSubfieldOver.subfieldUniformizer]
      show g.vE (((L.subfieldUniformizer ^ n * ((∏ i, C.t s i ^ a i : L.Eˣ) : L.E) : L.E)) : g.Eb) ≤ 1 ↔ _
      rw [e]
    rw [h2] at h1
    simp only [hA, map_zpow₀] at h1
    rw [h1]
    refine and_congr ?_ (forall_congr' fun i => ?_)
    · exact Iff.rfl
    · show g.vE ((L.subfieldUniformizer ^ n * L.subfieldUniformizer ^ a i : L.E) : g.Eb) ≤ 1 ↔ _
      have e : ((L.subfieldUniformizer ^ n * L.subfieldUniformizer ^ a i : L.E) : g.Eb) = L.ϖ ^ n * L.ϖ ^ a i := by simp [hz, DiscreteSubfieldOver.subfieldUniformizer]
      rw [e, map_mul, map_zpow₀, map_zpow₀]
  show (∀ s, g.vE (c * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ a i) ≤ 1) ↔ g.vE c ≤ 1 ∧ ∀ i, g.vE (c * L.ϖ ^ a i) ≤ 1
  simp only [hA, hB]
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨N, hN, n, hn⟩ := exists_valuation_pow_eq_zpow_uniformizer L.toDiscreteSubfieldOver c hc
  have h3 := hE n (fun i => (N : ℤ) * a i)
  have e1 : ∀ s, ∑ i, τ s i * ((N : ℤ) * a i) = (N : ℤ) * ∑ i, τ s i * a i := fun s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e1, ← hn] at h3
  constructor
  · intro h
    have h4 := h3.1 (fun s => (mul_zpow_le_one_iff_pow_mul_zpow_le_one _ _ hN).1 (h s))
    exact ⟨(pow_le_one_iff_of_nonneg zero_le hN.ne').1 h4.1, fun i => (mul_zpow_le_one_iff_pow_mul_zpow_le_one _ _ hN).2 (h4.2 i)⟩
  · rintro ⟨h1, h2⟩ s
    exact (mul_zpow_le_one_iff_pow_mul_zpow_le_one _ _ hN).2 (h3.2 ⟨pow_le_one₀ zero_le h1, fun i => (mul_zpow_le_one_iff_pow_mul_zpow_le_one _ _ hN).1 (h2 i)⟩ s)
end
end Desingularization.SemistableReduction.LevelIdeals
