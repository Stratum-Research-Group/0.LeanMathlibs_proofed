import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MemSpanOfTeichmullerMulMemSpan (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (ξ : WittVector p O), IsDistinguished Vp ξ → ∀ (τ : O), τ ≠ 0 → ∀ y : WittVector p O,
    WittVector.teichmuller p τ * y ∈ Ideal.span {ξ} → y ∈ Ideal.span {ξ}

def ExistsPointCentredAt (Vp : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (kb KY : Type u) [Field kb] [CharP kb p] [Field KY] [Algebra kb KY], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb →
    ∀ (A : Subalgebra kb KY), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A, ∀ f : R, f ≠ 0 → ¬ IsUnit f →
    ∃ φ : R →+* O, φ f ≠ 0 ∧ Vp.v (φ f) < 1 ∧ ∀ m : R, ¬ IsUnit m → Vp.v (φ m) < 1

def MemSpanProdPowOfPoints (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (kb KY : Type u) [Field kb] [CharP kb p] [Field KY] [Algebra kb KY], IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb →
    ∀ (A : Subalgebra kb KY), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A, ∀ {ι : Type} [Fintype ι] (x : ι → R) (α : ι → ℕ), (∀ i, Prime (x i) ∨ IsUnit (x i)) →
    ∀ c : R, (∀ φ : R →+* O, φ (∏ i, x i ^ α i) ≠ 0 → Vp.v (φ (∏ i, x i ^ α i)) < 1 →
      IsDVRLike Vp φ (∏ i, x i ^ α i) (∑ i, α i) → φ c ∈ Ideal.span {φ (∏ i, x i ^ α i)}) →
    c ∈ Ideal.span {∏ i, x i ^ α i}

def MulSubMulMemSpanOfRelation (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} (t : Fin m → Λ) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t)
    (y : Fin 4 → K) (hy : ∀ i, y i ∈ Q.R) (w : Fin 4 → WittVector p O),
    (∀ i, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (w i)) = Q.η ⟨y i, hy i⟩) →
    y 0 * y 1 = y 2 * y 3 → w 0 * w 1 - w 2 * w 3 ∈ Ideal.span {Q.ξ}

def ConstantCoeffDistinguishedMemSpan (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K K' : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ} (t : Fin m → Λ)
    (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c ι Q j τ →
    ∀ x ∈ Ideal.span {Q.ξ}, WittVector.constantCoeff x ∈ Ideal.span {∏ i, τ i ^ c.C.α i}

def NormEqOneIffIsUnitConstantCoeff (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K K' : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ} (t : Fin m → Λ)
    (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c ι Q j τ → ∀ (a : c.A) (s : c.S),
    Ideal.Quotient.mk _ s = c.fch.ι a → (Q.seminorm (ι (a : K)) = 1 ↔ IsUnit (WittVector.constantCoeff (j s)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
