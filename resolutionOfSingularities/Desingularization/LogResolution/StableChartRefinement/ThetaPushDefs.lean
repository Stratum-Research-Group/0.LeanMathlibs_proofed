import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def thetaPush (X : ChartTower p K a FF ℓA) (b : Bool) (P : K →ₐ[k] Ω) (u : Ω) (x : Fin X.e → Ω) : centerSubring X.C₁ →+* Ω :=
  X.T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring X.C₂)) fun i => restrictPoint P (centerSubring X.C₂) X.ν₂ * (x i / u))

noncomputable def pushedPoint (Y : PushedValuation X) : K →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion le_sup_left)

def ThetaPushNearPoint (Y : PushedValuation X) : Prop :=
  ∀ Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) →
    (∀ (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (centerSubring X.C₄))
        fun i => (adjoinTuple K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + Y.c) i / Y.u)) b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : centerSubring X.C₁,
      ‖thetaPush X true (pushedPoint Y) Y.u Y.c b - Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖ ≤
        θ * ‖Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖

def ThetaPushAdditive (Y : PushedValuation X) : Prop :=
  ∀ c' c'' : Fin X.e → Ω, IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append c' c'') 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u c' b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : centerSubring X.C₁,
      ‖thetaPush X true ϑ Y.u c'' b - thetaPush X true (pushedPoint Y) Y.u (c' + c'') b‖ ≤ θ * ‖thetaPush X true (pushedPoint Y) Y.u (c' + c'') b‖
end

def ThetaPushNearPointHahn : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaPushNearPoint Y

def ThetaPushAdditiveHahn : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaPushAdditive Y

end PushedFamilies
end Desingularization.LogResolution.PushedBall
