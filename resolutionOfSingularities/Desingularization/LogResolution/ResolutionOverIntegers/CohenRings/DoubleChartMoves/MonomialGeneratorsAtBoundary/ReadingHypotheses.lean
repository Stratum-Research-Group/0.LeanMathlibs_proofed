import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MoveLiftPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (IsMoveLift MoveLiftUnique)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

def ExistsTeichmullerLift (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (R : Subalgebra Λ K') (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : UntiltPoint Vp Λ K' t), R ∈ V → P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
    IsCenter P R → R ∈ spec c.A →
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P j τ ∧
      ∀ i, j (c.C.coord i) = WittVector.teichmuller p (τ i)

def OpenMoveHasMoveLift (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (cB : ZariskiChart p F₀.π F₀.X) (P Q : UntiltPoint Vp Λ K' t) (jB : cB.S →+* WittVector p O) (τB : Fin cB.n → O),
    P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cB (IsScalarTower.toAlgHom Λ K K') P jB τB → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true →
    ∃ (β : Fin cB.n → O) (jβ : cB.S →+* WittVector p O) (τβ : Fin cB.n → O), (∀ b, Vp.v (β b) < 1) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.IsMoveLift Vp cB.C N jB β jβ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift cB (IsScalarTower.toAlgHom Λ K K') Q jβ τβ

def NormEqOneOfZeroSectionUnit (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (R : Subalgebra Λ K') (D : NaturalChartAtPoint p F₀ N X' V R) (P : UntiltPoint Vp Λ K' t) (jP : D.c.S →+* WittVector p O)
    (τ : Fin D.c.n → O) (J : D.S₁ →+* WittVector p O) (β : Fin D.cB.n → O), IsCenter P R →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P jP τ → J.comp D.G.ι₁ = jP → (∀ b, J (D.G.bv b) = WittVector.teichmuller p (β b)) →
    (∀ b, Vp.v (β b) < 1) → IsDistinguished Vp (J D.G.FFn) → ∀ f, IsZeroSectionUnitAt p D f → untiltNorm Vp (J D.G.FFn) (J f) = 1

def PointReadingBound (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (R : Subalgebra Λ K') (D : NaturalChartAtPoint p F₀ N X' V R) (Q : UntiltPoint Vp Λ K' t) (J : D.S₁ →+* WittVector p O)
    (jβ : D.cB.S →+* WittVector p O) (τβ : Fin D.cB.n → O), R ∈ V → Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → IsCenter Q R →
    IsDistinguished Vp (J D.G.FFn) → J.comp D.G.ψ = jβ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') Q jβ τβ →
    (∀ a, (untiltNorm Vp (J D.G.FFn) (J (D.G.ι₁ (D.B.v a))) : ℝ) = Q.seminorm (X'.v a)) →
    untiltNorm Vp (J D.G.FFn) (J D.G.g) = 1 →
    ∀ (w : Fin (j + 1) → ℤ) (s : D.c.S) (a : D.c.A) (z : D.S₁) (m M : ℕ), s ∈ D.𝒢.𝒜 w →
      ((a : D.c.A) : K') ∈ X'.F.G.pc w → Ideal.Quotient.mk _ s = D.c.fch.ι a →
      D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m -
        D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M →
      (Q.seminorm ((a : D.c.A) : K') : ℝ) ≤ max (untiltNorm Vp (J D.G.FFn) (J z) : ℝ) ((untiltNorm Vp (J D.G.FFn) (J (D.G.ι₁ D.c.C.monomial)) : ℝ) ^ M) ∧
        (untiltNorm Vp (J D.G.FFn) (J z) : ℝ) ≤ max (Q.seminorm ((a : D.c.A) : K') : ℝ) ((untiltNorm Vp (J D.G.FFn) (J (D.G.ι₁ D.c.C.monomial)) : ℝ) ^ M)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ReadingHypotheses : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K'), IsBaseWithPositiveLevel p F₀ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N →
    ExistsTeichmullerLift p F₀ X' V Vp ∧ OpenMoveHasMoveLift p F₀ N X' V Vp ∧ NormEqOneOfZeroSectionUnit p F₀ N X' V Vp ∧ PointReadingBound p F₀ N X' V Vp ∧
      MoveLiftUnique Vp

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
