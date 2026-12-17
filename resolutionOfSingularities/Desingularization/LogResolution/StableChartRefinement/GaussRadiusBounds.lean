import Desingularization.LogResolution.StableChartRefinement.PushedPointData
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.le le_rfl)
  · have h2 := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rw [norm_neg, show a + -(a - b) = b by ring] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem norm_tau (D : PushedPointData X L) (i : Fin X.e) : ‖D.τ i‖ = D.Y.ru⁻¹ := by
  have h := (norm_eq_and_le_of_isGaussTuple D.hτc).1 (Fin.castAdd X.e i)
  simpa using h

theorem gaussRadius_pos (D : PushedPointData X L) : 0 < D.Y.ru := D.Y.ru_pos

theorem nnnorm_fourthScale_lt_gaussRadius (D : PushedPointData X L) : ‖((X.ν₄ : K) : Ω)‖₊ < D.Y.ru := by
  have h1 := X.ν_le.2.2
  have hρ0 : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
  have h2 : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * D.Y.ru := h1.trans_lt D.Y.ru_gt
  exact (mul_lt_mul_iff_right₀ hρ0).1 h2

theorem norm_fourthScale_mul_tau_le_one (D : PushedPointData X L) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * D.τ i‖ ≤ 1 := by
  rw [norm_mul, norm_tau]
  have h := nnnorm_fourthScale_lt_gaussRadius D
  have h0 := gaussRadius_pos D
  have h3 : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast h
  rw [NNReal.coe_inv]
  rw [mul_inv_le_iff₀ (by exact_mod_cast h0), one_mul]
  exact h3.le

theorem presentedFunctionRingOps (A : Type u) [CommRing A] [CompleteSpace Ω] [IsAlgClosed Ω] {g : Subring A} (I : Ideal A) : PresentedFunctionRingOps A Ω g I :=
  presentedFunctionBasics.2.1 A Ω g I

theorem norm_baseEmbedding_sub_lt_one_and_le_one [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (b : centerSubring X.C₃) :
    ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ < 1 ∧ ‖D.Q₀ (b : K)‖ ≤ 1 := by
  rw [D.hQ₀]
  have hf := X.h₄.hf b (liftToFinerChart X b) rfl
  have h := (presentedFunctionRingOps _ _).2.2.2.2.1 _ _ hf _ (isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D))
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart] using h

theorem exists_baseEmbedding_monomialCoords_eq_mul [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (i : Fin X.C₃.r) :
    ∃ hx : X.C₃.x i ∈ K, ∃ ε : Ω, ‖ε - 1‖ < 1 ∧ D.Q₀ ⟨X.C₃.x i, hx⟩ = X.C₃.x i * ε := by
  have hx : X.C₃.x i ∈ K := mem_of_mem_centerRing X.C₃ (X.C₃.x_mem i).1
  refine ⟨hx, ?_⟩
  let b : centerSubring X.C₃ := ⟨⟨X.C₃.x i, hx⟩, (X.C₃.x_mem i).1⟩
  have hmono : X.C₃.IsMonomial ((b : K) : Ω) := ⟨1, one_mem _, by simp, Pi.single i 1, by
    simp [b, Pi.single_apply, Finset.prod_ite_eq']⟩
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit b (liftToFinerChart X b) rfl hmono
  have hadm := isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D)
  have h := (presentedFunctionRingOps _ _).2.2.2.2.1 _ _ hy _ hadm
  refine ⟨y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * D.τ i), by simpa using h.1, ?_⟩
  have hq := D.hQ₀ b
  rw [hyT _ hadm] at hq
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart, b] using hq

end PushedPoint
end Desingularization.LogResolution.PushedBall
