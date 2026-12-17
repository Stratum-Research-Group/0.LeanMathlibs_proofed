import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGradedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

noncomputable def truncationIdeal {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'}
    {R : Subalgebra Λ K'} (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) : Ideal D.S₁ :=
  Ideal.span {D.G.ι₁ D.c.C.monomial ^ M₀, D.G.FFn}

structure OrbitNaturalData {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'}
    {R : Subalgebra Λ K'} (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) where
  hg : IsZeroSectionUnitAt p D D.G.g
  Xs : Finset D.S₁
  wX : D.S₁ → Fin (j + 1) → ℤ
  hXs : ∀ x ∈ Xs, x ∈ D.𝒢₁.𝒜 (wX x)
  ν : D.S₁
  ν' : D.S₁
  kν : ℕ
  wν : Fin (j + 1) → ℤ
  hνw : ν ∈ D.𝒢₁.𝒜 wν
  hd : 1 ≤ wν (Fin.last j)
  hνinv : ν * ν' - D.G.g ^ kν ∈ truncationIdeal p D M₀
  hres : ∀ (l : Fin (j + 1) → ℤ) (z : D.S₁), z ∈ D.𝒢₁.𝒜 l → ∃ (e kp kn : ℕ) (c₀ : D.S₁) (l₀ : Fin (j + 1) → ℤ),
    l₀ (Fin.last j) = 0 ∧ c₀ ∈ D.𝒢₁.𝒜 l₀ ∧
      z * D.G.g ^ e * ν ^ kn - c₀ * ν ^ kp ∈ Ideal.span (Xs : Set D.S₁) ⊔ truncationIdeal p D M₀
  hEX : ∀ (y : D.S₁) (n e : ℕ), D.G.g ^ e * (y - D.G.g ^ n) ∈ Ideal.span (Xs : Set D.S₁) ⊔ truncationIdeal p D M₀ →
    IsZeroSectionUnitAt p D y
  hmono : ∀ (a : D.S₁ → ℕ) (kp kn : ℕ), ∃ g' ∈ Ideal.span (lastWeightGenerators p D
      (∑ x ∈ Xs, (a x : ℤ) * wX x (Fin.last j) + ((kp : ℤ) - kn) * wν (Fin.last j))),
    ∃ c, IsZeroSectionUnitAt p D c ∧ g' * ν ^ kn - (∏ x ∈ Xs, x ^ a x) * ν ^ kp * c ∈ truncationIdeal p D M₀

def naturalGradedChart {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : NaturalChartAtPoint p F₀ N X' V R) (xsR : ∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R) : GradedChartAt p X'.F V R :=
  ⟨D.c, D.mem, D.inv, D.𝒢, D.hwt, D.hσ, xsR⟩
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsOrbitNaturalData : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ → StandingHypotheses p F₀ X' V Vp N →
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R →
  ∀ (x : Subalgebra Λ K') (D₀ : GradedChartAt p X'.F V R), IsClosedBoundaryPoint X'.F V x → x ≤ R → IsOrbitAdaptedAt p D₀ x →
  ∃ D : NaturalChartAtPoint p F₀ N X' V R, ∀ M₀, 1 ≤ M₀ → Nonempty (OrbitNaturalData p D M₀)

def ExistsOrbitAdaptedNaturalChart : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ → StandingHypotheses p F₀ X' V Vp N →
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R →
  ∀ (x : Subalgebra Λ K') (D₀ : GradedChartAt p X'.F V R), IsClosedBoundaryPoint X'.F V x → x ≤ R → IsOrbitAdaptedAt p D₀ x →
  ∃ (D : NaturalChartAtPoint p F₀ N X' V R) (xsR : ∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R),
    IsOrbitAdaptedAt p (naturalGradedChart p D xsR) x

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
