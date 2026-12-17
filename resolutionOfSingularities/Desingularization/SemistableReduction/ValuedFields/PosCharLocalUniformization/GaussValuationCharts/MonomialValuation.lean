import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.NormalMonomialChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.GaussValuation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.IntegralClosure
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation

theorem gaussNorm_monomial {C : Type u} [Field C] {σ : Type*} (vC : Valuation C ℝ≥0) (wt : (σ →₀ ℕ) → ℝ≥0)
    (a : σ →₀ ℕ) (γ : C) : chartGenerator vC wt (monomial a γ) = vC γ * wt a := by
  classical
  refine le_antisymm ((gaussNorm_le_iff _ _ _ _).mpr fun b => ?_) ?_
  · rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  · have := le_gaussNorm vC wt (monomial a γ) a
    rwa [coeff_monomial, if_pos rfl] at this

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) {r : ℕ} (κ : Type) (π : C)

noncomputable def restrictionMap (j : Option (Fin r)) : Fin r ⊕ κ → ℝ≥0 :=
  Sum.elim (fun i => if j = some i then vC π else 1) fun _ => 1

theorem radius_ne_zero (hπ : π ≠ 0) (j : Option (Fin r)) (i : Fin r ⊕ κ) : restrictionMap vC κ π j i ≠ 0 := by
  rcases i with i | i
  · show (if j = some i then vC π else 1) ≠ 0
    split_ifs
    · exact (Valuation.ne_zero_iff vC).mpr hπ
    · exact one_ne_zero
  · exact one_ne_zero

theorem radius_le (hπ1 : vC π ≤ 1) (j : Option (Fin r)) (i : Fin r ⊕ κ) : restrictionMap vC κ π j i ≤ 1 := by
  rcases i with i | i
  · show (if j = some i then vC π else 1) ≤ 1
    split_ifs
    · exact hπ1
    · exact le_rfl
  · exact le_rfl

noncomputable def VertexIndex (hπ : π ≠ 0) (j : Option (Fin r)) : Valuation (MvPolynomial (Fin r ⊕ κ) C) ℝ≥0 :=
  gaussValuation vC (weight (restrictionMap vC κ π j)) (weightOf_ne_top _ (radius_ne_zero vC κ π hπ j)) (weightOf_add _)

theorem monomialValuation_monomial (hπ : π ≠ 0) (j : Option (Fin r)) (a : Fin r ⊕ κ →₀ ℕ) (γ : C) :
    VertexIndex vC κ π hπ j (monomial a γ) = vC γ * weight (restrictionMap vC κ π j) a := gaussNorm_monomial _ _ _ _

theorem monomialValuation_C (hπ : π ≠ 0) (j : Option (Fin r)) (γ : C) : VertexIndex vC κ π hπ j (MvPolynomial.C γ) = vC γ := by
  rw [← monomial_zero', monomialValuation_monomial, weight, Finsupp.prod_zero_index, mul_one]

theorem monomialValuation_X (hπ : π ≠ 0) (j : Option (Fin r)) (k : Fin r ⊕ κ) : VertexIndex vC κ π hπ j (X k) = restrictionMap vC κ π j k := by
  rw [X, monomialValuation_monomial, map_one, one_mul, weight]
  simp [Finsupp.prod_single_index]

noncomputable def chartCoordinate (C : Type u) [Field C] (r : ℕ) (κ : Type) : MvPolynomial (Fin r ⊕ κ) C := ∏ i, X (Sum.inl i)

theorem X_pow_ne_zero : chartCoordinate C r κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _

theorem monomialValuation_X_pow (hπ : π ≠ 0) (j : Option (Fin r)) : VertexIndex vC κ π hπ j (chartCoordinate C r κ) = ∏ i, restrictionMap vC κ π j (Sum.inl i) := by
  rw [chartCoordinate, map_prod]
  exact Finset.prod_congr rfl fun i _ => monomialValuation_X vC κ π hπ j _

noncomputable def ParameterIndex (hπ : π ≠ 0) (j : Option (Fin r)) :
    Valuation (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) ℝ≥0 :=
  (VertexIndex vC κ π hπ j).extendToLocalization (S := nonZeroDivisors _)
    (fun f hf => by
      rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, VertexIndex, gaussValuation_apply]
      exact gaussNorm_ne_zero _ _ (weightOf_ne_top _ (radius_ne_zero vC κ π hπ j)) f (nonZeroDivisors.ne_zero hf)) _

theorem monomialNorm_algebraMap (hπ : π ≠ 0) (j : Option (Fin r)) (f : MvPolynomial (Fin r ⊕ κ) C) :
    ParameterIndex vC κ π hπ j (algebraMap _ _ f) = VertexIndex vC κ π hπ j f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

variable {κ} (x : Fin r → L) (z : κ → L)

noncomputable def chartMap (hind : AlgebraicIndependent C (Sum.elim x z)) :
    FractionRing (MvPolynomial (Fin r ⊕ κ) C) →+* L :=
  IsFractionRing.lift (A := (MvPolynomial (Fin r ⊕ κ) C)) (K := (FractionRing (MvPolynomial (Fin r ⊕ κ) C)))
    (g := (aeval (Sum.elim x z) : (MvPolynomial (Fin r ⊕ κ) C) →ₐ[C] L).toRingHom)
    (show Function.Injective (aeval (Sum.elim x z) : (MvPolynomial (Fin r ⊕ κ) C) →ₐ[C] L) from hind)

theorem chartMap_algebraMap (hind : AlgebraicIndependent C (Sum.elim x z)) (f : MvPolynomial (Fin r ⊕ κ) C) :
    chartMap x z hind (algebraMap _ _ f) = aeval (Sum.elim x z) f :=
  IsFractionRing.lift_algebraMap _ _

theorem algebraMap_X_pow_ne_zero : algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (chartCoordinate C r κ) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_pow_ne_zero (C := C) (r := r) κ)

theorem order_algebraMap (γ : vC.integer) : algebraMap vC.integer L γ = algebraMap C L (γ : C) := rfl

theorem lift_comp_algebraMap (hπ : π ≠ 0) (hπ1 : vC π ≤ 1) (hind : AlgebraicIndependent C (Sum.elim x z)) (b : L)
    (hb : b ∈ chartBaseMonomial vC r κ π x z) :
    ∃ β, chartMap x z hind β = b ∧ (∀ j, ParameterIndex vC κ π hπ j β ≤ 1) ∧
      ∃ (N : ℕ) (d : MvPolynomial (Fin r ⊕ κ) C), algebraMap _ _ d = algebraMap _ _ (chartCoordinate C r κ) ^ N * β := by
  induction hb using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with (hu | ⟨i, rfl⟩) | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (MvPolynomial.C π) / algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (chartCoordinate C r κ), ?_, fun j => ?_, 1, MvPolynomial.C π, ?_⟩
      · rw [map_div₀, chartMap_algebraMap, chartMap_algebraMap, aeval_C, chartCoordinate, map_prod]
        simp only [aeval_X, Sum.elim_inl]
      · rw [map_div₀, monomialNorm_algebraMap, monomialNorm_algebraMap, monomialValuation_C, monomialValuation_X_pow]
        rcases j with _ | i0
        · simp [restrictionMap, hπ1]
        · simp only [restrictionMap, Sum.elim_inl, Option.some.injEq, Finset.prod_ite_eq, Finset.mem_univ, if_true]
          rw [div_self ((Valuation.ne_zero_iff vC).mpr hπ)]
      · rw [pow_one, mul_div_cancel₀ _ algebraMap_X_pow_ne_zero]
    · refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (X (Sum.inl i)), ?_, fun j => ?_, 0, X (Sum.inl i), by simp⟩
      · rw [chartMap_algebraMap, aeval_X, Sum.elim_inl]
      · rw [monomialNorm_algebraMap, monomialValuation_X]; exact radius_le vC κ π hπ1 j _
    · refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (X (Sum.inr k)), ?_, fun j => ?_, 0, X (Sum.inr k), by simp⟩
      · rw [chartMap_algebraMap, aeval_X, Sum.elim_inr]
      · rw [monomialNorm_algebraMap, monomialValuation_X]; exact radius_le vC κ π hπ1 j _
  | algebraMap γ =>
    refine ⟨algebraMap (MvPolynomial (Fin r ⊕ κ) C) (FractionRing (MvPolynomial (Fin r ⊕ κ) C)) (MvPolynomial.C (γ : C)), ?_, fun j => ?_, 0, MvPolynomial.C (γ : C), by simp⟩
    · rw [chartMap_algebraMap, aeval_C, order_algebraMap]
    · rw [monomialNorm_algebraMap, monomialValuation_C]; exact γ.2
  | add u₁ u₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, e₁, n₁, N₁, d₁, hd₁⟩ := h₁
    obtain ⟨β₂, e₂, n₂, N₂, d₂, hd₂⟩ := h₂
    refine ⟨β₁ + β₂, by rw [map_add, e₁, e₂], fun j => Valuation.map_add_le _ (n₁ j) (n₂ j),
      N₁ + N₂, d₁ * chartCoordinate C r κ ^ N₂ + d₂ * chartCoordinate C r κ ^ N₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hd₁, hd₂]
    ring
  | mul u₁ u₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, e₁, n₁, N₁, d₁, hd₁⟩ := h₁
    obtain ⟨β₂, e₂, n₂, N₂, d₂, hd₂⟩ := h₂
    refine ⟨β₁ * β₂, by rw [map_mul, e₁, e₂], fun j => ?_, N₁ + N₂, d₁ * d₂, ?_⟩
    · rw [map_mul]; exact mul_le_one' (n₁ j) (n₂ j)
    · rw [map_mul, hd₁, hd₂]; ring

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
