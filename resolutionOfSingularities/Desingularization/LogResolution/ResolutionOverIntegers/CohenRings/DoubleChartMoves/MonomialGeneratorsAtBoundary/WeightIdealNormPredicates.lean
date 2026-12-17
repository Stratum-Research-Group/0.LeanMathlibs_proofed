import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

def IsUnitAtPointInChartRing {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : GradedChartAtPoint p F₀ X' V R) (v : D.c.S) : Prop :=
  ∃ v' : D.c.A, IsUnitIn R ((v' : D.c.A) : K') ∧ ∃ y : D.c.S,
    Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) v - D.c.fch.ι v' = Ideal.Quotient.mk _ (D.c.C.monomial * y)

def IsZeroSectionUnitAt {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : NaturalChartAtPoint p F₀ N X' V R) (f : D.S₁) : Prop :=
  ∃ a' : D.c.A, IsUnitIn R ((a' : D.c.A) : K') ∧ ∃ y : D.c.S,
    D.G.e (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) f)) - D.c.fch.ι a' =
      Ideal.Quotient.mk _ (D.c.C.monomial * y)

def lastWeightGenerators {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : NaturalChartAtPoint p F₀ N X' V R) (kk : ℤ) : Set D.S₁ :=
  {x | ∃ (a : Fin D.c.n → ℕ) (w : Fin (j + 1) → ℤ) (v : D.c.S), v ∈ D.𝒢.𝒜 w ∧
    (∃ v' : D.c.A, ((v' : D.c.A) : K') ∈ X'.F.G.pc w ∧ IsUnitIn R ((v' : D.c.A) : K') ∧ ∃ y : D.c.S,
      Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) v - D.c.fch.ι v' = Ideal.Quotient.mk _ (D.c.C.monomial * y)) ∧
    (∃ (w'' : Fin (j + 1) → ℤ) (u : K'), u ∈ X'.F.G.pc w'' ∧ IsUnitIn R u ∧
      (∑ i, (a i : ℤ) • D.𝒢.wt i + w) (Fin.last j) = kk + w'' (Fin.last j)) ∧
    x = D.G.ι₁ ((∏ i, D.c.C.coord i ^ a i) * v)}

def HasMonomialGeneratorsModAdicPower {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : NaturalChartAtPoint p F₀ N X' V R) : Prop :=
  ∀ (M₀ : ℕ) (w : Fin (j + 1) → ℤ) (a : D.c.S) (z : D.S₁) (m : ℕ), a ∈ D.𝒢.𝒜 w →
    D.G.tS a * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m -
      D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M₀ →
    ∃ f₀ : D.S₁, IsZeroSectionUnitAt p D f₀ ∧
      z * f₀ ∈ Ideal.span (lastWeightGenerators p D (w (Fin.last j))) ⊔ Ideal.span {D.G.ι₁ D.c.C.monomial ^ M₀, D.G.FFn}

def HasMonomialGeneratorsAtBoundary (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K') : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∃ D : NaturalChartAtPoint p F₀ N X' V R, HasMonomialGeneratorsModAdicPower p D

def OpenMoveValuationComparison (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (R : Subalgebra Λ K') (D : NaturalChartAtPoint p F₀ N X' V R) (P Q : UntiltPoint Vp Λ K' t), R ∈ V → P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → IsCenter P R →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true →
    ∃ ν : D.S₁ → ℝ, (∀ x, 0 ≤ ν x ∧ ν x ≤ 1) ∧ (∀ x y, ν (x * y) = ν x * ν y) ∧
      (∀ x y, ν (x + y) ≤ max (ν x) (ν y)) ∧
      (∀ f, IsZeroSectionUnitAt p D f → ν f = 1) ∧
      (∀ (a : Fin D.c.n → ℕ) (v : D.c.S), IsUnitAtPointInChartRing p D.toGradedChartAtPoint v →
        ν (D.G.ι₁ ((∏ i, D.c.C.coord i ^ a i) * v)) = P.seminorm ((∏ i, D.c.xA i ^ a i : D.c.A) : K')) ∧
      (∀ (w : Fin (j + 1) → ℤ) (s : D.c.S) (a : D.c.A) (z : D.S₁) (m M : ℕ), s ∈ D.𝒢.𝒜 w →
        ((a : D.c.A) : K') ∈ X'.F.G.pc w → Ideal.Quotient.mk _ s = D.c.fch.ι a →
        D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m -
          D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M →
        Q.seminorm ((a : D.c.A) : K') ≤ max (ν z) (ν (D.G.ι₁ D.c.C.monomial) ^ M) ∧
          ν z ≤ max (Q.seminorm ((a : D.c.A) : K')) (ν (D.G.ι₁ D.c.C.monomial) ^ M))

abbrev IsBaseWithPositiveLevel (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) : Prop := IsBase F₀.toEquivariantBoundaryVariety (some N) ∧ 1 ≤ N
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsHomogeneousFraction : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
  (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K') (R : Subalgebra Λ K')
  (D : GradedChartAtPoint p F₀ X' V R) (w : Fin (j + 1) → ℤ) (h : K'),
  h ∈ R → h ∈ X'.F.G.pc w → ∃ (w' : Fin (j + 1) → ℤ) (a b : D.c.A), ((a : D.c.A) : K') ∈ X'.F.G.pc (w + w') ∧
    ((b : D.c.A) : K') ∈ X'.F.G.pc w' ∧ IsUnitIn R ((b : D.c.A) : K') ∧ h = ((a : D.c.A) : K') / ((b : D.c.A) : K')

def OpenMovePreservesTubeAndCenter : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K'), IsBaseWithPositiveLevel p F₀ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → ∀ P Q : UntiltPoint Vp Λ K' t, P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧ ∀ R ∈ V, IsCenter Q R → IsCenter P R

def HasOpenMoveValuationComparison : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K'), IsBaseWithPositiveLevel p F₀ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → OpenMoveValuationComparison p F₀ N X' V Vp

def WeightIdealNormLeAlongMoves : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K'), IsBaseWithPositiveLevel p F₀ N → HasMonomialGeneratorsAtBoundary p F₀ N X' V →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → ∀ (lw : ℤ) (P Q : UntiltPoint Vp Λ K' t), P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) Q ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) P

def WeightIdealNormConstantOfMonomialGenerators : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  HasMonomialGeneratorsAtBoundary p F₀ N X' V →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → ∀ (lw : ℕ), lw < r → ∀ (P Q : UntiltPoint Vp Λ K' t),
    P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) P

def MonomialGeneratorsAtBoundaryExist : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ → StandingHypotheses p F₀ X' V Vp N → HasMonomialGeneratorsAtBoundary p F₀ N X' V

def WeightIdealNormConstantAlongMoves : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → BoundedSeminormsArePullbacks Vp κ → StandingHypotheses p F₀ X' V Vp N → ∀ (lw : ℕ), lw < r → ∀ (P Q : UntiltPoint Vp Λ K' t),
    P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (weightIdeal X'.F.G lw) P

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
