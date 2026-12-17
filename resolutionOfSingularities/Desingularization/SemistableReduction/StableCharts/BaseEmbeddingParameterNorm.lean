import Desingularization.SemistableReduction.StableCharts.PushedEmbeddingData
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rw [norm_neg, show a + -(a - b) = b by ring] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem norm_ratio (D : PushedEmbeddingData X L) (i : Fin X.e) : ‖D.τ i‖ = D.Y.ru⁻¹ := by
  have := (norm_eq_and_norm_coeff_le_of_isGaussTuple D.hτc).1 (Fin.castAdd X.e i)
  simpa using this

theorem point_parameterNorm_pos (D : PushedEmbeddingData X L) : 0 < D.Y.ru := D.Y.ru_pos

theorem nnnorm_fourthNormalizer_lt_parameterNorm (D : PushedEmbeddingData X L) : ‖((X.ν₄ : K) : Ω)‖₊ < D.Y.ru := by
  have h1 := X.ν_le.2.2
  have hρ0 : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
  have : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * D.Y.ru := h1.trans_lt D.Y.ru_gt
  exact (mul_lt_mul_iff_right₀ hρ0).1 this

theorem norm_fourthNormalizer_mul_ratio_le_one (D : PushedEmbeddingData X L) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * D.τ i‖ ≤ 1 := by
  rw [norm_mul, norm_ratio]
  have h := nnnorm_fourthNormalizer_lt_parameterNorm D
  have h0 := point_parameterNorm_pos D
  have : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast h
  rw [NNReal.coe_inv]
  rw [mul_inv_le_iff₀ (by exact_mod_cast h0), one_mul]
  exact this.le

theorem henselianFunctionRingOps (A : Type u) [CommRing A] [CompleteSpace Ω] [IsAlgClosed Ω] (I : Ideal A) : Desingularization.HenselianFunctions.HenselianFunctionRingOps A Ω I :=
  Desingularization.HenselianFunctions.henselian_function_axioms.2.1 A Ω I

theorem norm_baseEmbedding_sub_lt_one_and_le_one [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (b : chartSubring X.C₃) :
    ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ < 1 ∧ ‖D.Q₀ (b : K)‖ ≤ 1 := by
  rw [D.hQ₀]
  have hf := X.h₄.hf b (liftToRefinement X b) rfl
  have h := (henselianFunctionRingOps _ _).2.2.2.2.1 _ _ hf _ (isAdmissible_evalPoint_restrictPoint X.C₄ (norm_fourthNormalizer_mul_ratio_le_one D))
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToRefinement] using h

theorem exists_baseEmbedding_monomialCoordinates_eq_mul [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (i : Fin X.C₃.r) :
    ∃ hx : X.C₃.x i ∈ K, ∃ ε : Ω, ‖ε - 1‖ < 1 ∧ D.Q₀ ⟨X.C₃.x i, hx⟩ = X.C₃.x i * ε := by
  have hx : X.C₃.x i ∈ K := mem_of_mem_localRing X.C₃ (X.C₃.x_mem i).1
  refine ⟨hx, ?_⟩
  let b : chartSubring X.C₃ := ⟨⟨X.C₃.x i, hx⟩, (X.C₃.x_mem i).1⟩
  have hmono : X.C₃.IsMonomial ((b : K) : Ω) := ⟨1, one_mem _, by simp, Pi.single i 1, by
    simp [b, Pi.single_apply, Finset.prod_ite_eq']⟩
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit b (liftToRefinement X b) rfl hmono
  have hadm := isAdmissible_evalPoint_restrictPoint X.C₄ (norm_fourthNormalizer_mul_ratio_le_one D)
  have h := (henselianFunctionRingOps _ _).2.2.2.2.1 _ _ hy _ hadm
  refine ⟨y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * D.τ i), by simpa using h.1, ?_⟩
  have := D.hQ₀ b
  rw [hyT _ hadm] at this
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToRefinement, b] using this

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
