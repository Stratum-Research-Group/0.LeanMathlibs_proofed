import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def IdealMonomialOnTorsorResolutionOfWideWindow : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (j : ℕ) (H : BundledBoundaryVariety.{u} Λ p t j) (Hp : BundledBoundaryVariety.{u} Λ p t (j + 1)) [Algebra H.K Hp.K] [IsScalarTower Λ H.K Hp.K]
    (Tp : Hp.K) (r₀ : ℕ) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (If : IdealSheaf Λ H.K),
    H.F.p = p → (∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R) → (∀ R ∈ H.F.X, IsPrincipalAt H.F.π R) →
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections H.F) →
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal r₀ Tp Hp.F → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal →
    4 * (Algebra.trdeg Λ Hp.K + m + e + 1) + 1 ≤ (r₀ : Cardinal) →
    MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t Hp.F →
    TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ →
    IsCoherentIdeal H.F.X If → H.F.G.IsHomogeneousIdeal H.F.X If → (∀ R ∈ H.F.X, ∃ f ∈ R, f ≠ 0 ∧ If R = spanIn R {f}) →
    ∀ M' : ℕ, ∃ JJ : IdealSheaf Λ Hp.K, Hp.F.IsAdmissibleIdeal Hp.F.X JJ ∧ (∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x) ∧
      ∀ P : UntiltPoint Vp Λ H.K t, P ∈ boundaryPoints H.F H.F.X →
        IdealNormGrowsLinearlyOnBalls (pullback H.F.X H.F.π) H.F.X If P (untiltIdealNorm H.F.X H.F.π P ^ M') →
        ∀ P' : UntiltPoint Vp Λ Hp.K t, UntiltRestrictsTo (IsScalarTower.toAlgHom Λ H.K Hp.K) P' P → P' ∈ boundaryPoints Hp.F Hp.F.X →
          P'.seminorm Tp ^ r₀ = untiltIdealNorm H.F.X H.F.π P →
          IsMonomialTimesVanishingParameterAt Hp.F (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X If) P'
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
