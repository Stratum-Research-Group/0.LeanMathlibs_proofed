import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}

def IsBaseChartTransitionMatrix (Vp : PerfectCompleteValuation p O) (t : Fin m → k) (ι : K →ₐ[k] K') (cB₁ cB₂ : ZariskiChart p π U)
    (h : cB₁.S) (Jb : Matrix (Fin cB₂.n) (Fin cB₁.n) cB₁.S) (mb N : ℕ) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (P : UntiltPoint Vp k K' t) (jP₁ : cB₁.S →+* WittVector p O) (τ₁ : Fin cB₁.n → O)
    (jP₂ : cB₂.S →+* WittVector p O) (τ₂ : Fin cB₂.n → O) (ϖ : O),
    IsChartLift cB₁ ι P jP₁ τ₁ → IsChartLift cB₂ ι P jP₂ τ₂ → IsUnit (jP₁ h) →
    Vp.v ϖ = Vp.v (∏ i, τ₁ i ^ cB₁.C.α i) →
    ∀ (β : Fin cB₁.n → O) (β' : Fin cB₂.n → O),
    (∀ i, WittVector.constantCoeff (jP₁ h) ^ mb * β' i -
        ∑ j, WittVector.constantCoeff (jP₁ (Jb i j)) * β j ∈ Ideal.span {ϖ}) →
    ∀ (jb : cB₁.S →+* WittVector p O) (jb' : cB₂.S →+* WittVector p O),
    IsMoveLift Vp cB₁.C N jP₁ β jb → IsMoveLift Vp cB₂.C N jP₂ β' jb' →
    IsDistinguished Vp (jb (cB₁.C.definingEquation p)) → IsDistinguished Vp (jb' (cB₂.C.definingEquation p)) →
    ∀ (Q : UntiltPoint Vp k K t) (τb : Fin cB₁.n → O) (j'' : cB₂.S →+* WittVector p O) (τ'' : Fin cB₂.n → O),
    IsChartLift cB₁ (AlgHom.id k K) Q jb τb → IsChartLift cB₂ (AlgHom.id k K) Q j'' τ'' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp cB₂.C jb' j'' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cB₂.C jb' j'' ≤ Vp.v ϖ ^ (N + 1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
