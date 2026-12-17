import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConstancyConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def ExistsCompatibleLogLiftCharts (i : ℕ) : Prop :=
  MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (Ψ : IdealSheaf Λ (T.Kf 0)) (mm : IdealSheaf Λ (T.Kf (i+1))) (Vt : PointSpace Λ (T.Kf (i+1))),
    IsStableOnCube V t B T 0 Ψ → (∀ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ), IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) mm R) →
    IsOpenSubspace Vt (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm) →
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt →
    ∀ P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F Vt,
    ∀ (c' : ZariskiChart p (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt) (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      IsChartLift c' (AlgHom.id Λ (T.Kf (i+1))) P₁ j' τ' →
      ∃ (c : ZariskiChart p (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) (normalizedBlowup (T.X' 0).F.X Ψ)) (c'' : ZariskiChart p (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt)
        (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C) (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O),
        (∀ a ∈ c.A, baseEmbedding T (i+1) a ∈ c''.A) ∧
        (∀ (a : T.Kf 0) (ha : a ∈ c.A) (ha'' : baseEmbedding T (i+1) a ∈ c''.A) (s : c.S),
          Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨baseEmbedding T (i+1) a, ha''⟩) ∧
        IsChartLift c'' (AlgHom.id Λ (T.Kf (i+1))) P₁ j'' τ''

def cubeVariablePow (i : ℕ) (e : Fin (i+1) → ℕ) : T.Kf (i+1) := ∏ l, (T.X' (i+1)).v l ^ e l

def GradedPiecesAreMonomialMultiples (i : ℕ) : Prop :=
  ∀ (d : Fin (i+1) → ℤ), ∀ f ∈ (T.X' (i+1)).F.G.pc d, ∃ (b : K) (e₁ e₂ : Fin (i+1) → ℕ),
    (∀ l, (e₁ l : ℤ) - e₂ l = d l) ∧ f * cubeVariablePow T i e₂ = algebraMap K (T.Kf (i+1)) b * cubeVariablePow T i e₁

def ExistsCubeChartOverBaseChart (i : ℕ) : Prop :=
  ∀ A : Subalgebra Λ (T.Kf 0), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ (T.X' 0).F.X →
    ∃ C : Subalgebra Λ (T.Kf (i+1)), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C ∧ (T.X' (i+1)).F.G.IsHomogeneous C ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C ⊆ (T.X' (i+1)).F.X ∧
      (∀ R'' ∈ (T.X' (i+1)).F.X, ∀ P₁ : UntiltPoint V Λ (T.Kf (i+1)) t, IsCenter P₁ R'' →
        ∀ P₀ : UntiltPoint V Λ (T.Kf 0) t, OrderReductionOnBalls.UntiltRestrictsTo (baseEmbedding T (i+1)) P₁ P₀ → (∃ R₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, IsCenter P₀ R₀) →
        R'' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C) ∧
      ∀ f ∈ C, ∀ (b : K) (e₁ e₂ : Fin (i+1) → ℕ), f * cubeVariablePow T i e₂ = algebraMap K (T.Kf (i+1)) b * cubeVariablePow T i e₁ →
        algebraMap K (T.Kf 0) b ∈ A

def CubeVariablePowersAreMonomials (i : ℕ) : Prop :=
  ∀ R'' ∈ (T.X' (i+1)).F.X, ∀ R : Subalgebra Λ (T.Kf (i+1)), IsLocalSubalgebra R → Dominates R R'' →
    ∀ e : Fin (i+1) → ℕ, cubeVariablePow T i e ∈ boundaryMonoid (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) R

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianChartInputsOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      ∀ i, ExistsCompatibleLogLiftCharts V t T i ∧ GradedPiecesAreMonomialMultiples T i ∧ ExistsCubeChartOverBaseChart V t T i ∧ CubeVariablePowersAreMonomials T i

def TowerFrameBallPropertyOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, OrderReductionOnBalls.UnitBallEqChartBallOne V t (T.X' i).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
