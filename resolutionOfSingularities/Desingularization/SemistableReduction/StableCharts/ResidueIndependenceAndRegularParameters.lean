import Desingularization.SemistableReduction.StableCharts.ChartPushDownHypotheses
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsRegularParametersOfStandardEtaleAdjoin : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (x : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) (θ : Ω)
    (G : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]),
    IsAffineModel w K (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))) →
    AlgebraicIndependent k (Sum.elim x (Sum.elim y W)) → G.Monic →
    (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ = 0 →
    w ((derivative (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom)).eval θ) = 1 →
    (∀ i, w (x i) < 1) → (∀ j, w (y j) < 1) →
    ∃ (c' : ℕ) (y' : Fin c' → Ω),
      (∀ j, y' j ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))) ∧ w (y' j) < 1) ∧
      (∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))), w f < 1 →
        MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))))) (Sum.elim x y') f) ∧
      ringKrullDim (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))))) = (r + c' : ℕ)
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def ExistsAlgebraicIndependentResiduesEqResidueTrdeg : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesAffineModel Z H₀ →
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∃ (m : ℕ) (W : Fin m → Ω),
    (∀ l, W l ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))) ∧ Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W ∧
    m = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) ϑ.fieldRange)

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
