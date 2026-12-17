import Desingularization.SemistableReduction.StableCharts.PolydiscSeriesIdentity
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem transportAgreesAtBase_of_largeField (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (Y : PushedEmbedding X) : TransportAgreesAtBase Y := by
  intro b f hf
  let b₃ : chartSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
  rw [Y.Q_eq b₃ f hf]
  obtain ⟨c₂, ht₂, hm₂, hs₂⟩ := MonomialActionSeries.exists_hasSum_evalPoint_of_isMonomialActionExtension hT (X.h₂ true) b
  obtain ⟨c₄, ht₄, hm₄, hs₄⟩ := MonomialActionSeries.exists_hasSum_evalPoint_of_isMonomialActionExtension hT X.h₄ b₃
  have hiso : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) K.val := TowerOverChart.WordEvaluation.isPointOverValuation_of_norm_eq (fun _ => rfl)
  have hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
        X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
    intro s hs
    have e₂ := congrArg (fun g => g b) ((X.h₂ true).act K.val s hiso hs)
    have e₄ := congrArg (fun g => g b₃) (X.h₄.act K.val s hiso hs)
    simp only [if_true] at e₂
    exact e₂.trans e₄.symm
  have hc := MonomialActionSeries.mul_pow_degree_eq_of_hasSum_eq_on_polydisc hB hG X c₂ c₄ ((X.ν₂ : K) : Ω) ((X.ν₄ : K) : Ω) (X.ν₂ : K).2 (X.ν₄ : K).2
    (norm_le_one_of_mem_localRing X.C₂ X.ν₂.2) (norm_le_one_of_mem_localRing X.C₄ X.ν₄.2) ht₂ ht₄ hm₂ hm₄
    (fun s => X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b)
    (fun s => X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃)
    (fun s hs => hs₂ _ hs) (fun s hs => hs₄ _ hs) hag
  have h2 := hs₂ _ (norm_secondNormalizer_mul_normalizedParameter_le_one Y)
  have h4 := hs₄ _ (MonomialActionSeries.norm_fourthNormalizer_mul_normalizedParameter_le_one Y)
  have e : (fun d => c₂ d * ∏ i, (((X.ν₂ : K) : Ω) * normalizedParameter Y i) ^ d i) =
      fun d => c₄ d * ∏ i, (((X.ν₄ : K) : Ω) * normalizedParameter Y i) ^ d i := by
    funext d
    rw [MonomialActionSeries.prod_const_mul_pow_eq_pow_degree_mul, MonomialActionSeries.prod_const_mul_pow_eq_pow_degree_mul, ← mul_assoc, ← mul_assoc, hc d]
  rw [e] at h2
  exact h2.unique h4

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
