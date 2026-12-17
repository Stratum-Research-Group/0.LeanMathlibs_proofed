import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure GradedLogLiftAtPoint (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K')
    (R : Subalgebra Λ K') where
  c : ZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : ZariskiChart p F₀.π F₀.X
  B : BaseLogLift p cB.C l c.C
  mem : R ∈ spec c.A
  hΦ : ∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
    ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.L.Φ sB)
  hv : ∀ a, ∃ a' : c.A, (a' : K') = X'.v a ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.v a)
  inv : X'.F.G.IsHomogeneous c.A
  𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C l
  hwt : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ X'.F.G.pc (𝒢.wt i)
  hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 X'.F.G c.A (c.C.definingEquation p) c.fch.ι
  hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒢.𝒜 0
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ nonUnitsIn R
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable (p : ℕ) [Fact p.Prime]

structure GradedChartAt {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (R : Subalgebra Λ K) where
  c : ZariskiChart p (pullback F.X F.π) V
  mem : R ∈ spec c.A
  inv : F.G.IsHomogeneous c.A
  𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j
  hwt : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)
  hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 F.G c.A (c.C.definingEquation p) c.fch.ι
  xsR : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ nonUnitsIn R

def IsClosedBoundaryPoint {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (x : Subalgebra Λ K) : Prop :=
  x ∈ V ∧ (1 : K) ∉ pullback F.X F.π x ∧ ∀ y ∈ V, (1 : K) ∉ pullback F.X F.π y → y ≤ x → y = x

def IsOrbitAdaptedAt {j : ℕ} {F : EquivariantBoundaryVariety Λ K (j + 1)} {V : PointSpace Λ K} {R : Subalgebra Λ K} (D : GradedChartAt p F V R)
    (x : Subalgebra Λ K) : Prop :=
  x ∈ spec D.c.A ∧ (∀ i, ((D.c.xA i : D.c.A) : K) ∈ F.G.pc (D.𝒢.wt i)) ∧
  ∃ (iν : Fin D.c.n) (Io : Finset (Fin D.c.n)),
    iν ∉ Io ∧ D.c.C.xs ⊆ Io ∧ (∀ i ∈ Io, ((D.c.xA i : D.c.A) : K) ∈ nonUnitsIn x) ∧
    ∃ ν : D.c.Aˣ, (ν : D.c.A) = D.c.xA iν ∧ 1 ≤ D.𝒢.wt iν (Fin.last j) ∧
    (∀ i, i ∉ Io → i ≠ iν → D.𝒢.wt i (Fin.last j) = 0) ∧
    (∀ (l : Fin (j + 1) → ℤ) (a : D.c.A), (a : K) ∈ F.G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : D.c.A),
      l₀ (Fin.last j) = 0 ∧ (c₀ : K) ∈ F.G.pc l₀ ∧
      a - c₀ * ((ν ^ k : D.c.Aˣ) : D.c.A) ∈ Ideal.span ((fun i => D.c.xA i) '' (Io : Set (Fin D.c.n)))) ∧
    ∀ (l : Fin (j + 1) → ℤ) (a : D.c.A), l (Fin.last j) = 0 → (a : K) ∈ F.G.pc l →
      a ∉ Ideal.span ((fun i => D.c.xA i) '' (Io : Set (Fin D.c.n))) →
      ∃ b : D.c.A, a * b - 1 ∈ Ideal.span ((fun i => D.c.xA i) '' (Io : Set (Fin D.c.n)))
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsGradedChartAt : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t)
    (W V : PointSpace Λ K) (R : Subalgebra Λ K),
    F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → R ∈ V → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∀ T : Finset K, (∀ f ∈ T, f ∈ R ∧ ∃ l', f ∈ F.G.pc l') →
    ∃ D : GradedChartAt p F.toEquivariantBoundaryVariety V R, ∀ f ∈ T, f ∈ D.c.A

def ExistsOrbitAdaptedChart : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K (j + 1) p t)
    (W V : PointSpace Λ K) (R : Subalgebra Λ K) (r : ℕ),
    F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → 1 ≤ r →
    (∀ R' ∈ V, ∃ (d : Fin j → ℤ) (u : K), u ∈ F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R' u) →
    R ∈ V → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∀ T : Finset K, (∀ f ∈ T, f ∈ R ∧ ∃ l', f ∈ F.G.pc l') →
    ∃ (x : Subalgebra Λ K) (D : GradedChartAt p F.toEquivariantBoundaryVariety V R), IsClosedBoundaryPoint F.toEquivariantBoundaryVariety V x ∧ x ≤ R ∧
      IsOrbitAdaptedAt p D x ∧ ∀ f ∈ T, f ∈ D.c.A

def ExistsBaseChartAtPoint : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
  (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (W : PointSpace Λ K') (R : Subalgebra Λ K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  X'.F.IsBlowupModel W → R ∈ W → (1 : K') ∉ pullback X'.F.X X'.F.π R →
  ∃ cB : ZariskiChart p F₀.π F₀.X, (∀ a ∈ cB.A, algebraMap K K' a ∈ R) ∧
    pullback X'.F.X X'.F.π R = spanIn R {algebraMap K K' (((∏ i, cB.xA i ^ cB.C.α i : cB.A)) : K)} ∧
    ∀ i ∈ cB.C.xs, algebraMap K K' ((cB.xA i : cB.A) : K) ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R

def LogCoordsAreSncAt : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t)
  (V : PointSpace Λ K) (R : Subalgebra Λ K) (D : GradedChartAt p F.toEquivariantBoundaryVariety V R),
  IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
  (∀ m ∈ boundaryMonoid (pullback F.X F.π) R, ∃ (a : Fin D.c.n → ℕ) (w : K), (∀ i ∉ D.c.C.xs, a i = 0) ∧ IsUnitIn R w ∧
      m = (∏ i, ((D.c.xA i : D.c.A) : K) ^ a i) * w) ∧
  (∀ (a b : Fin D.c.n → ℕ) (w w' : K), (∀ i ∉ D.c.C.xs, a i = 0) → (∀ i ∉ D.c.C.xs, b i = 0) → IsUnitIn R w →
      IsUnitIn R w' → (∏ i, ((D.c.xA i : D.c.A) : K) ^ a i) * w = (∏ i, ((D.c.xA i : D.c.A) : K) ^ b i) * w' → a = b)

def ExistsGradedLogLiftAt : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (R : Subalgebra Λ K') (D : GradedChartAt p X'.F V R) (cB : ZariskiChart p F₀.π F₀.X),
  IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R → (1 : K') ∉ pullback X'.F.X X'.F.π R →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A) →
  pullback X'.F.X X'.F.π R = spanIn R {algebraMap K K' (((∏ i, cB.xA i ^ cB.C.α i : cB.A)) : K)} →
  (∀ i ∈ cB.C.xs, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
    algebraMap K K' ((cB.xA i : cB.A) : K) = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w) →
  (∀ b, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
    X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w) →
  (∀ (a b : Fin D.c.n → ℕ) (w w' : K'), (∀ i ∉ D.c.C.xs, a i = 0) → (∀ i ∉ D.c.C.xs, b i = 0) → IsUnitIn R w →
      IsUnitIn R w' → (∏ i, ((D.c.xA i : D.c.A) : K') ^ a i) * w = (∏ i, ((D.c.xA i : D.c.A) : K') ^ b i) * w' → a = b) →
  Nonempty (GradedLogLiftAtPoint p F₀ X' V R)

def ExistsDomainShrinking : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (R : Subalgebra Λ K'), IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R →
  (1 : K') ∉ pullback X'.F.X X'.F.π R → GradedLogLiftAtPoint p F₀ X' V R → Nonempty (GradedChartAtPoint p F₀ X' V R)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
