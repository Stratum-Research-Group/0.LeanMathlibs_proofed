import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def thetaPushOnChart (X : ChartTowerData p K a FF ℓA) (b : Bool) (P : K →ₐ[k] Ω) (u : Ω) (x : Fin X.e → Ω) : chartSubring X.C₁ →+* Ω :=
  X.T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (chartSubring X.C₂)) fun i => restrictPoint P (chartSubring X.C₂) X.ν₂ * (x i / u))

noncomputable def baseEmbedding (Y : PushedEmbedding X) : K →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion le_sup_left)

def ThetaPushNearShiftedPoint (Y : PushedEmbedding X) : Prop :=
  ∀ Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) →
    (∀ (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (chartSubring X.C₄))
        fun i => (adjoinTuple K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + Y.c) i / Y.u)) b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b - Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖ ≤
        θ * ‖Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖

def ThetaPushAdditive (Y : PushedEmbedding X) : Prop :=
  ∀ c' c'' : Fin X.e → Ω, IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append c' c'') 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u c' b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true ϑ Y.u c'' b - thetaPushOnChart X true (baseEmbedding Y) Y.u (c' + c'') b‖ ≤ θ * ‖thetaPushOnChart X true (baseEmbedding Y) Y.u (c' + c'') b‖
end

def ThetaPushNearShiftedPointInHahnField : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaPushNearShiftedPoint Y

def ThetaPushAdditiveInHahnField : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaPushAdditive Y

end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
