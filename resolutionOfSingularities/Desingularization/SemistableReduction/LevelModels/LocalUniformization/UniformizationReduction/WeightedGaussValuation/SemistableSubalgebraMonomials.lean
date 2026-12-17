import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.VertexGaussValuation
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) {r : ℕ} {κ : Type} (π : C)

theorem exists_le_inl_exponents_eq_or_attained (a : Fin r ⊕ κ →₀ ℕ) (M : ℕ) :
    ∃ μ, μ ≤ M ∧ (∀ i, μ ≤ a (Sum.inl i)) ∧ (μ = M ∨ ∃ i0, μ = a (Sum.inl i0)) := by
  by_cases h : ∃ i, a (Sum.inl i) < M
  · obtain ⟨i, hi⟩ := h
    obtain ⟨i0, -, h0⟩ := Finset.exists_min_image Finset.univ (fun i => a (Sum.inl i)) ⟨i, Finset.mem_univ _⟩
    exact ⟨a (Sum.inl i0), (h0 i (Finset.mem_univ _)).trans hi.le, fun j => h0 j (Finset.mem_univ _),
      Or.inr ⟨i0, rfl⟩⟩
  · simp only [not_exists, not_lt] at h
    exact ⟨M, le_rfl, h, Or.inl rfl⟩

theorem monomialWeight_vertexRadii_none (a : Fin r ⊕ κ →₀ ℕ) : monomialWeight (vertexRadii vC κ π none) a = 1 := by
  have : vertexRadii (r := r) vC κ π none = fun _ => 1 := funext (by rintro (i | i) <;> simp [vertexRadii])
  simp [monomialWeight, this, Finsupp.prod]

theorem monomialWeight_vertexRadii_some (i0 : Fin r) (a : Fin r ⊕ κ →₀ ℕ) : monomialWeight (vertexRadii vC κ π (some i0)) a = vC π ^ a (Sum.inl i0) := by
  rw [monomialWeight, Finsupp.prod_eq_single (Sum.inl i0)]
  · simp [vertexRadii]
  · intro k _ hk
    rcases k with k | k
    · have : i0 ≠ k := fun h => hk (by rw [h])
      simp [vertexRadii, this]
    · simp [vertexRadii]
  · intro _; exact pow_zero _

theorem prod_vertexRadii_none : ∏ i : Fin r, vertexRadii vC κ π none (Sum.inl i) = 1 := by simp [vertexRadii]

theorem prod_vertexRadii_some (i0 : Fin r) : ∏ i : Fin r, vertexRadii vC κ π (some i0) (Sum.inl i) = vC π := by simp [vertexRadii]

variable (x : Fin r → L) (z : κ → L)

theorem sumElim_mem_semistableSubalgebra (k : Fin r ⊕ κ) : Sum.elim x z k ∈ semistableSubalgebra vC r κ π x z := by
  rcases k with i | k
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)

theorem div_prod_mem_semistableSubalgebra : algebraMap C L π / ∏ i, x i ∈ semistableSubalgebra vC r κ π x z :=
  Algebra.subset_adjoin (Or.inl (Or.inl rfl))

theorem aeval_monomial_div_pow_mem_semistableSubalgebra (hπ : π ≠ 0) (hxp0 : (∏ i, x i) ≠ 0) (a : Fin r ⊕ κ →₀ ℕ) (c : C) (M : ℕ)
    (hb : ∀ j, vC c * monomialWeight (vertexRadii vC κ π j) a ≤ (∏ i, vertexRadii vC κ π j (Sum.inl i)) ^ M) :
    aeval (Sum.elim x z) (monomial a c) / (∏ i, x i) ^ M ∈ semistableSubalgebra vC r κ π x z := by
  classical
  obtain ⟨μ, hμM, hμa, hμ⟩ := exists_le_inl_exponents_eq_or_attained a M
  obtain ⟨m0, rfl⟩ : ∃ m0, M = μ + m0 := ⟨M - μ, by omega⟩
  have hpos : 0 < vC π := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff vC).mpr hπ)
  have hπL : algebraMap C L π ≠ 0 := (map_ne_zero _).mpr hπ
  have hm0 : vC c ≤ vC π ^ m0 := by
    rcases hμ with hμ | ⟨i0, hμ⟩
    · have hm : m0 = 0 := by omega
      subst hm
      have := hb none
      rwa [monomialWeight_vertexRadii_none, prod_vertexRadii_none, one_pow, mul_one] at this
    · have := hb (some i0)
      rw [monomialWeight_vertexRadii_some, prod_vertexRadii_some, ← hμ, pow_add] at this
      have h2 : vC π ^ μ * vC c ≤ vC π ^ μ * vC π ^ m0 := by rw [mul_comm]; exact this
      exact le_of_mul_le_mul_left h2 (pow_pos hpos μ)
  let e' : Fin r ⊕ κ →₀ ℕ := ∑ i, Finsupp.single (Sum.inl i) μ
  have he' : e' ≤ a := by
    intro k
    rcases k with i | k
    · simp only [e', Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Sum.inl.injEq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hμa i
    · simp [e']
  have hE : ∀ s : Finset (Fin r), (∑ i ∈ s, Finsupp.single (Sum.inl i) μ : Fin r ⊕ κ →₀ ℕ).prod
      (fun k n => Sum.elim x z k ^ n) = ∏ i ∈ s, x i ^ μ := by
    intro s
    refine Finset.induction_on s (by simp) fun i s hi ih => ?_
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      Finsupp.prod_add_index' (h := fun k n => Sum.elim x z k ^ n) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ih, Finsupp.prod_single_index (h := fun k n => Sum.elim x z k ^ n) (pow_zero _)]
    rfl
  have hsplit : a.prod (fun k n => Sum.elim x z k ^ n) =
      (a - e').prod (fun k n => Sum.elim x z k ^ n) * (∏ i, x i) ^ μ := by
    conv_lhs => rw [← tsub_add_cancel_of_le he']
    rw [Finsupp.prod_add_index' (h := fun k n => Sum.elim x z k ^ n) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      hE, Finset.prod_pow]
  have hY : (a - e').prod (fun k n => Sum.elim x z k ^ n) ∈ semistableSubalgebra vC r κ π x z := by
    rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun k _ => pow_mem (sumElim_mem_semistableSubalgebra vC π x z k) _
  have hmem : c / π ^ m0 ∈ vC.integer := by
    rw [Valuation.mem_integer_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hm0 (by positivity)
  have hc0 : algebraMap C L (c / π ^ m0) ∈ semistableSubalgebra vC r κ π x z :=
    Subalgebra.algebraMap_mem (semistableSubalgebra vC r κ π x z) (⟨_, hmem⟩ : vC.integer)
  have key : aeval (Sum.elim x z) (monomial a c) / (∏ i, x i) ^ (μ + m0) =
      algebraMap C L (c / π ^ m0) * (algebraMap C L π / ∏ i, x i) ^ m0 *
        (a - e').prod (fun k n => Sum.elim x z k ^ n) := by
    rw [aeval_monomial, hsplit, map_div₀, map_pow]
    generalize (∏ i, x i) = X at hxp0 ⊢
    have h1 : algebraMap C L π ^ m0 ≠ 0 := pow_ne_zero _ hπL
    have h2 : X ^ m0 ≠ 0 := pow_ne_zero _ hxp0
    have h3 : X ^ μ ≠ 0 := pow_ne_zero _ hxp0
    rw [div_pow, pow_add, div_eq_iff (mul_ne_zero h3 h2)]
    field_simp
  rw [key]
  exact mul_mem (mul_mem hc0 (pow_mem (div_prod_mem_semistableSubalgebra vC π x z) _)) hY

theorem fractionRingLiftAeval_mem_semistableSubalgebra (hπ : π ≠ 0) (hind : AlgebraicIndependent C (Sum.elim x z)) (ζ : (FractionRing (MvPolynomial (Fin r ⊕ κ) C))) (M : ℕ)
    (h : (MvPolynomial (Fin r ⊕ κ) C)) (hh : algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) h = algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (prodX C r κ) ^ M * ζ)
    (hv : ∀ j, vertexValuationFractionRing vC κ π hπ j ζ ≤ 1) : fractionRingLiftAeval x z hind ζ ∈ semistableSubalgebra vC r κ π x z := by
  have hxp : fractionRingLiftAeval x z hind (algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (prodX C r κ)) = ∏ i, x i := by
    rw [fractionRingLiftAeval_algebraMap, prodX, map_prod]; simp
  have hxp0 : (∏ i, x i) ≠ 0 := by rw [← hxp]; exact (map_ne_zero _).mpr algebraMap_prodX_ne_zero
  have hζ : fractionRingLiftAeval x z hind ζ = aeval (Sum.elim x z) h / (∏ i, x i) ^ M := by
    rw [eq_div_iff (pow_ne_zero _ hxp0), ← hxp, ← map_pow, ← map_mul, mul_comm, ← hh, fractionRingLiftAeval_algebraMap]
  have hb : ∀ j a, vC (h.coeff a) * monomialWeight (vertexRadii vC κ π j) a ≤ (∏ i, vertexRadii vC κ π j (Sum.inl i)) ^ M := by
    intro j a
    have e := congrArg (vertexValuationFractionRing vC κ π hπ j) hh
    rw [map_mul, map_pow, vertexValuationFractionRing_algebraMap, vertexValuationFractionRing_algebraMap, vertexGaussValuation_prodX] at e
    have : vertexGaussValuation vC κ π hπ j h ≤ (∏ i, vertexRadii vC κ π j (Sum.inl i)) ^ M := by
      rw [e]; exact mul_le_of_le_one_right (by positivity) (hv j)
    exact (le_weightedGaussNorm vC (monomialWeight (vertexRadii vC κ π j)) h a).trans this
  rw [hζ, h.as_sum, map_sum, Finset.sum_div]
  exact Subalgebra.sum_mem _ fun a _ => aeval_monomial_div_pow_mem_semistableSubalgebra vC π x z hπ hxp0 a (h.coeff a) M fun j => hb j a

end
end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
