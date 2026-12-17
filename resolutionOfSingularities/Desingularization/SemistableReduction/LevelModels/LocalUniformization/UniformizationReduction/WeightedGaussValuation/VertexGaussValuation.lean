import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.SemistableSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.WeightedGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.IntegralityOverValuationRing
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation

theorem weightedGaussNorm_monomial {C : Type u} [Field C] {σ : Type*} (vC : Valuation C ℝ≥0) (wt : (σ →₀ ℕ) → ℝ≥0)
    (a : σ →₀ ℕ) (γ : C) : weightedGaussNorm vC wt (monomial a γ) = vC γ * wt a := by
  classical
  refine le_antisymm ((weightedGaussNorm_le_iff _ _ _ _).mpr fun b => ?_) ?_
  · rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  · have := le_weightedGaussNorm vC wt (monomial a γ) a
    rwa [coeff_monomial, if_pos rfl] at this

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) {r : ℕ} (κ : Type) (π : C)

noncomputable def vertexRadii (j : Option (Fin r)) : Fin r ⊕ κ → ℝ≥0 :=
  Sum.elim (fun i => if j = some i then vC π else 1) fun _ => 1

theorem vertexRadii_ne_zero (hπ : π ≠ 0) (j : Option (Fin r)) (i : Fin r ⊕ κ) : vertexRadii vC κ π j i ≠ 0 := by
  rcases i with i | i
  · show (if j = some i then vC π else 1) ≠ 0
    split_ifs
    · exact (Valuation.ne_zero_iff vC).mpr hπ
    · exact one_ne_zero
  · exact one_ne_zero

theorem vertexRadii_le_one (hπ1 : vC π ≤ 1) (j : Option (Fin r)) (i : Fin r ⊕ κ) : vertexRadii vC κ π j i ≤ 1 := by
  rcases i with i | i
  · show (if j = some i then vC π else 1) ≤ 1
    split_ifs
    · exact hπ1
    · exact le_rfl
  · exact le_rfl

noncomputable def vertexGaussValuation (hπ : π ≠ 0) (j : Option (Fin r)) : Valuation (MvPolynomial (Fin r ⊕ κ) C) ℝ≥0 :=
  weightedGaussValuation vC (monomialWeight (vertexRadii vC κ π j)) (monomialWeight_ne_zero _ (vertexRadii_ne_zero vC κ π hπ j)) (monomialWeight_add _)

theorem vertexGaussValuation_monomial (hπ : π ≠ 0) (j : Option (Fin r)) (a : Fin r ⊕ κ →₀ ℕ) (γ : C) :
    vertexGaussValuation vC κ π hπ j (monomial a γ) = vC γ * monomialWeight (vertexRadii vC κ π j) a := weightedGaussNorm_monomial _ _ _ _

theorem vertexGaussValuation_C (hπ : π ≠ 0) (j : Option (Fin r)) (γ : C) : vertexGaussValuation vC κ π hπ j (MvPolynomial.C γ) = vC γ := by
  rw [← monomial_zero', vertexGaussValuation_monomial, monomialWeight, Finsupp.prod_zero_index, mul_one]

theorem vertexGaussValuation_X (hπ : π ≠ 0) (j : Option (Fin r)) (k : Fin r ⊕ κ) : vertexGaussValuation vC κ π hπ j (X k) = vertexRadii vC κ π j k := by
  rw [X, vertexGaussValuation_monomial, map_one, one_mul, monomialWeight]
  simp [Finsupp.prod_single_index]

noncomputable def prodX (C : Type u) [Field C] (r : ℕ) (κ : Type) : MvPolynomial (Fin r ⊕ κ) C := ∏ i, X (Sum.inl i)

theorem prodX_ne_zero : prodX C r κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _

theorem vertexGaussValuation_prodX (hπ : π ≠ 0) (j : Option (Fin r)) : vertexGaussValuation vC κ π hπ j (prodX C r κ) = ∏ i, vertexRadii vC κ π j (Sum.inl i) := by
  rw [prodX, map_prod]
  exact Finset.prod_congr rfl fun i _ => vertexGaussValuation_X vC κ π hπ j _

noncomputable def vertexValuationFractionRing (hπ : π ≠ 0) (j : Option (Fin r)) :
    Valuation (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) ℝ≥0 :=
  (vertexGaussValuation vC κ π hπ j).extendToLocalization (S := nonZeroDivisors _)
    (fun f hf => by
      rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, vertexGaussValuation, weightedGaussValuation_apply]
      exact weightedGaussNorm_ne_zero _ _ (monomialWeight_ne_zero _ (vertexRadii_ne_zero vC κ π hπ j)) f (nonZeroDivisors.ne_zero hf)) _

theorem vertexValuationFractionRing_algebraMap (hπ : π ≠ 0) (j : Option (Fin r)) (f : MvPolynomial (Fin r ⊕ κ) C) :
    vertexValuationFractionRing vC κ π hπ j (algebraMap _ _ f) = vertexGaussValuation vC κ π hπ j f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

variable {κ} (x : Fin r → L) (z : κ → L)

noncomputable def fractionRingLiftAeval (hind : AlgebraicIndependent C (Sum.elim x z)) :
    FractionRing (MvPolynomial (Fin r ⊕ κ) C) →+* L :=
  IsFractionRing.lift (A := (MvPolynomial (Fin r ⊕ κ) C)) (K := (FractionRing (MvPolynomial (Fin r ⊕ κ) C)))
    (g := (aeval (Sum.elim x z) : (MvPolynomial (Fin r ⊕ κ) C) →ₐ[C] L).toRingHom)
    (show Function.Injective (aeval (Sum.elim x z) : (MvPolynomial (Fin r ⊕ κ) C) →ₐ[C] L) from hind)

theorem fractionRingLiftAeval_algebraMap (hind : AlgebraicIndependent C (Sum.elim x z)) (f : MvPolynomial (Fin r ⊕ κ) C) :
    fractionRingLiftAeval x z hind (algebraMap _ _ f) = aeval (Sum.elim x z) f :=
  IsFractionRing.lift_algebraMap _ _

theorem algebraMap_prodX_ne_zero : algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (prodX C r κ) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (prodX_ne_zero (C := C) (r := r) κ)

theorem algebraMap_integer_apply (γ : vC.integer) : algebraMap vC.integer L γ = algebraMap C L (γ : C) := rfl

theorem exists_lift_of_mem_semistableSubalgebra (hπ : π ≠ 0) (hπ1 : vC π ≤ 1) (hind : AlgebraicIndependent C (Sum.elim x z)) (b : L)
    (hb : b ∈ semistableSubalgebra vC r κ π x z) :
    ∃ β, fractionRingLiftAeval x z hind β = b ∧ (∀ j, vertexValuationFractionRing vC κ π hπ j β ≤ 1) ∧
      ∃ (N : ℕ) (d : MvPolynomial (Fin r ⊕ κ) C), algebraMap _ _ d = algebraMap _ _ (prodX C r κ) ^ N * β := by
  induction hb using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with (hu | ⟨i, rfl⟩) | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (MvPolynomial.C π) / algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (prodX C r κ), ?_, fun j => ?_, 1, MvPolynomial.C π, ?_⟩
      · rw [map_div₀, fractionRingLiftAeval_algebraMap, fractionRingLiftAeval_algebraMap, aeval_C, prodX, map_prod]
        simp only [aeval_X, Sum.elim_inl]
      · rw [map_div₀, vertexValuationFractionRing_algebraMap, vertexValuationFractionRing_algebraMap, vertexGaussValuation_C, vertexGaussValuation_prodX]
        rcases j with _ | i0
        · simp [vertexRadii, hπ1]
        · simp only [vertexRadii, Sum.elim_inl, Option.some.injEq, Finset.prod_ite_eq, Finset.mem_univ, if_true]
          rw [div_self ((Valuation.ne_zero_iff vC).mpr hπ)]
      · rw [pow_one, mul_div_cancel₀ _ algebraMap_prodX_ne_zero]
    · refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (X (Sum.inl i)), ?_, fun j => ?_, 0, X (Sum.inl i), by simp⟩
      · rw [fractionRingLiftAeval_algebraMap, aeval_X, Sum.elim_inl]
      · rw [vertexValuationFractionRing_algebraMap, vertexGaussValuation_X]; exact vertexRadii_le_one vC κ π hπ1 j _
    · refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (X (Sum.inr k)), ?_, fun j => ?_, 0, X (Sum.inr k), by simp⟩
      · rw [fractionRingLiftAeval_algebraMap, aeval_X, Sum.elim_inr]
      · rw [vertexValuationFractionRing_algebraMap, vertexGaussValuation_X]; exact vertexRadii_le_one vC κ π hπ1 j _
  | algebraMap γ =>
    refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (MvPolynomial.C (γ : C)), ?_, fun j => ?_, 0, MvPolynomial.C (γ : C), by simp⟩
    · rw [fractionRingLiftAeval_algebraMap, aeval_C, algebraMap_integer_apply]
    · rw [vertexValuationFractionRing_algebraMap, vertexGaussValuation_C]; exact γ.2
  | add u₁ u₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, e₁, n₁, N₁, d₁, hd₁⟩ := h₁
    obtain ⟨β₂, e₂, n₂, N₂, d₂, hd₂⟩ := h₂
    refine ⟨β₁ + β₂, by rw [map_add, e₁, e₂], fun j => Valuation.map_add_le _ (n₁ j) (n₂ j),
      N₁ + N₂, d₁ * prodX C r κ ^ N₂ + d₂ * prodX C r κ ^ N₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hd₁, hd₂]
    ring
  | mul u₁ u₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, e₁, n₁, N₁, d₁, hd₁⟩ := h₁
    obtain ⟨β₂, e₂, n₂, N₂, d₂, hd₂⟩ := h₂
    refine ⟨β₁ * β₂, by rw [map_mul, e₁, e₂], fun j => ?_, N₁ + N₂, d₁ * d₂, ?_⟩
    · rw [map_mul]; exact mul_le_one' (n₁ j) (n₂ j)
    · rw [map_mul, hd₁, hd₂]; ring

end
end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
