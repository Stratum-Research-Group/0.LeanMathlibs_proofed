import Desingularization.LogResolution.StableChartRefinement.CoefficientComparison
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem imageEqTransitionAtBasePoint_of_isLargeHahnField (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (Y : PushedValuation X) : ImageEqTransitionAtBasePoint Y := by
  intro b f hf
  let b₃ : centerSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
  rw [Y.Q_eq b₃ f hf]
  obtain ⟨c₂, ht₂, hm₂, hs₂⟩ := SeriesExpansion.exists_tendsto_hasSum_evalPoint hT (X.h₂ true) b
  obtain ⟨c₄, ht₄, hm₄, hs₄⟩ := SeriesExpansion.exists_tendsto_hasSum_evalPoint hT X.h₄ b₃
  have hiso : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val := ChartPointTower.IsometricLetterExtension.isIsometricPoint_of_norm_apply_eq (fun _ => rfl)
  have hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
        X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
    intro s hs
    have e₂ := congrArg (fun g => g b) ((X.h₂ true).act K.val s hiso hs)
    have e₄ := congrArg (fun g => g b₃) (X.h₄.act K.val s hiso hs)
    simp only [if_true] at e₂
    exact e₂.trans e₄.symm
  have hc := SeriesExpansion.coeff_mul_pow_degree_eq_of_hasSum_eq hB hG X c₂ c₄ ((X.ν₂ : K) : Ω) ((X.ν₄ : K) : Ω) (X.ν₂ : K).2 (X.ν₄ : K).2
    (norm_le_one_of_mem_centerRing X.C₂ X.ν₂.2) (norm_le_one_of_mem_centerRing X.C₄ X.ν₄.2) ht₂ ht₄ hm₂ hm₄
    (fun s => X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b)
    (fun s => X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃)
    (fun s hs => hs₂ _ hs) (fun s hs => hs₄ _ hs) hag
  have h2 := hs₂ _ (norm_secondScale_mul_normalizedParameter_le_one Y)
  have h4 := hs₄ _ (SeriesExpansion.norm_fourthScale_mul_normalizedParameter_le_one Y)
  have e : (fun d => c₂ d * ∏ i, (((X.ν₂ : K) : Ω) * normalizedParameter Y i) ^ d i) =
      fun d => c₄ d * ∏ i, (((X.ν₄ : K) : Ω) * normalizedParameter Y i) ^ d i := by
    funext d
    rw [SeriesExpansion.prod_mul_pow_eq_pow_degree_mul, SeriesExpansion.prod_mul_pow_eq_pow_degree_mul, ← mul_assoc, ← mul_assoc, hc d]
  rw [e] at h2
  exact h2.unique h4

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
