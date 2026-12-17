import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def LiftIsFractionAtZeroSectionOfFaithful : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  1 ≤ N → IsBase F₀.toEquivariantBoundaryVariety (some N) → MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  StandingHypotheses p F₀ X' V Vp N → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ (R : Subalgebra Λ K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∀ (S₁ : Type u) [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁) (hg : ZeroSection.zeroSectionModMonomial G₀ g₀ = 1),
    IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) →
    ∀ T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)),
      (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB)))) →
      (∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))) →
      ∀ h ∈ D.c.A, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
        ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
          y ∉ u.comap (ZeroSection.zeroSectionAway G₀ g₀ hg) ∧ T h * algebraMap _ _ y = algebraMap _ _ x

def LiftCoordinateIsUnitRatioAtZeroSectionOfFaithful : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  1 ≤ N → IsBase F₀.toEquivariantBoundaryVariety (some N) → MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  StandingHypotheses p F₀ X' V Vp N → ExistsFractionWithBoundaryDenominator Λ p κ red s t φ →
  ∀ (R : Subalgebra Λ K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∀ (S₁ : Type u) [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁) (hg : ZeroSection.zeroSectionModMonomial G₀ g₀ = 1),
    ∀ [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))],
    ∀ T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)),
      (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB)))) →
      (∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))) →
      ∀ i ∈ D.c.C.xs, algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))) ≠ 0 ∧
        ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime], ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
          y ∉ u.comap (ZeroSection.zeroSectionAway G₀ g₀ hg) ∧ x ∉ u.comap (ZeroSection.zeroSectionAway G₀ g₀ hg) ∧
          ZeroSection.zeroSectionAway G₀ g₀ hg x = ZeroSection.zeroSectionAway G₀ g₀ hg y ∧
          T ((D.c.xA i : D.c.A) : K') * algebraMap _ _ y =
            algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))) *
              algebraMap _ _ x

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
