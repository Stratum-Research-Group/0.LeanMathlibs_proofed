import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ReducedPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

def ExistsWittLiftOfUntiltPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → ∀ {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
  (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : BaseLogLift p CB l C) (N : ℕ) (G : NaturalPolydiscAlgebra p B N S₁) (ξ : WittVector p O), IsDistinguished Vp ξ →
  ∀ η₁ : S₁ →+* UntiltRing Vp ξ, ∃ (τ : Fin n → O) (β : Fin nB → O) (J : S₁ →+* WittVector p O),
    (∀ i, J (G.ι₁ (C.coord i)) = WittVector.teichmuller p (τ i)) ∧ (∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) ∧
    ∀ z, Ideal.Quotient.mk (Ideal.span {ξ}) (J z) = η₁ z

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def LiftMemValuationAndCoordinateValuationEqOfFaithful : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  1 ≤ N → IsBase F₀.toEquivariantBoundaryVariety (some N) → MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  StandingHypotheses p F₀ X' V Vp N → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ (R : Subalgebra Λ K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∀ (S₁ : Type u) [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁) (hg : ZeroSection.zeroSectionModMonomial G₀ g₀ = 1),
    ∀ [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))],
    ∀ T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)),
      (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
        T (algebraMap K K' (a : K)) = algebraMap _ _ (algebraMap _ (Localization.Away
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB)))) →
      (∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))) →
      ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra Λ K'), R' ∈ spec D.c.A →
        (∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u) →
        ∀ W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))),
          IsDiscreteValuationRing W →
          (∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (ZeroSection.zeroSectionAway G₀ g₀ hg) →
            algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x /
              algebraMap _ _ y ∈ W) →
          (∀ x ∈ u.comap (ZeroSection.zeroSectionAway G₀ g₀ hg), W.valuation (algebraMap _ (FractionRing (Localization.Away
            (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1) →
          (∀ h ∈ R', T h ∈ W) ∧ ∀ i ∈ D.c.C.xs, W.valuation (T ((D.c.xA i : D.c.A) : K')) =
            W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
              (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))))

def ExistsFractionOffBoundary : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandingHypotheses p F₀ X' V Vp N →
  ∀ (cB : ZariskiChart p F₀.π F₀.X) (R : Subalgebra Λ K'), R ∈ V → (1 : K') ∈ pullback X'.F.X X'.F.π R →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v), IsUnitIn R s ∧ h = a / s

def ExistsTubePointOfChartLift : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandingHypotheses p F₀ X' V Vp N →
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (u : Ideal (c.S ⧸ Ideal.span {c.C.definingEquation p})) [u.IsPrime]
    (R' : Subalgebra Λ K'), R' ∈ spec c.A → (∀ a : c.A, (a : K') ∈ nonUnitsIn R' ↔ c.fch.ι a ∈ u) →
    ∀ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsLift Vp c.C j τ → IsDistinguished Vp (j (c.C.definingEquation p)) →
      (∀ s, Vp.v (WittVector.constantCoeff (j s)) < 1 ↔ Ideal.Quotient.mk _ s ∈ u) →
      ∃ P : UntiltPoint Vp Λ K' t, P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P j τ ∧ IsCenter P R'

def ExistsOpenMoveOfWittLift : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  1 ≤ N → IsBase F₀.toEquivariantBoundaryVariety (some N) → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (R : Subalgebra Λ K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (S₁ : Type u) [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁)
    (ξ : WittVector p O), IsDistinguished Vp ξ → ∀ (J : S₁ →+* WittVector p O) (β : Fin D.cB.n → O) (τ : Fin D.c.n → O),
    (∀ b, Vp.v (β b) < 1) → (∀ b, J (G₀.bv b) = WittVector.teichmuller p (β b)) → J G₀.FFn ∈ Ideal.span {ξ} →
    (∀ i, J (G₀.ι₁ (D.c.C.coord i)) = WittVector.teichmuller p (τ i)) →
    ∀ P : UntiltPoint Vp Λ K' t, P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P (J.comp G₀.ι₁) τ →
    ∀ ηQ : K' →+* UntiltField Vp ξ,
      (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
        ηQ (algebraMap K K' (a : K)) = algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ (J (G₀.ψ sB)))) →
      (∀ a, ηQ (X'.v a) = algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ (J (G₀.ι₁ (D.B.v a))))) →
      ∃ Q : UntiltPoint Vp Λ K' t, Q.ξ = ξ ∧ (∀ h, Q.seminorm h = (untiltFieldNorm Vp ξ (ηQ h) : ℝ)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
