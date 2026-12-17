import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def VarsAreMonomial (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K') : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∀ a, X'.v a ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R

variable (p : ℕ) [Fact p.Prime]

structure GradedLogLiftAt (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K')
    (R : Subalgebra k K') where
  c : BoundaryZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : BoundaryZariskiChart p F₀.π F₀.X
  B : BaseChartLift p cB.C l c.C
  mem : R ∈ spec c.A
  hΦ : ∀ sB, ((c.σ (B.L.Φ sB) : c.A) : K') = algebraMap K K' ((cB.σ sB : cB.A) : K)
  hv : ∀ a, ((c.σ (B.v a) : c.A) : K') = X'.v a
  inv : X'.F.G.IsHomogeneous c.A
  𝒜 : (Fin l → ℤ) → AddSubgroup c.S
  grA : GradedRing 𝒜
  wt : Fin c.n → Fin l → ℤ
  hwt : ∀ i, c.C.coord i ∈ 𝒜 (wt i)
  hFF0 : c.C.equation p ∈ 𝒜 0
  hσ : ∀ l' s, s ∈ 𝒜 l' → ((c.σ s : c.A) : K') ∈ X'.F.G.pc l'
  hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒜 0
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.σ (c.C.coord i) : c.A) : K') ∈ nonUnitsIn R
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable (p : ℕ)

structure GradedChartAt {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (R : Subalgebra k K) where
  c : BoundaryZariskiChart p (pullback F.X F.π) V
  mem : R ∈ spec c.A
  inv : F.G.IsHomogeneous c.A
  𝒜 : (Fin j → ℤ) → AddSubgroup c.S
  grA : GradedRing 𝒜
  wt : Fin c.n → Fin j → ℤ
  hwt : ∀ i, c.C.coord i ∈ 𝒜 (wt i)
  hFF0 : c.C.equation p ∈ 𝒜 0
  hσ : ∀ l' s, s ∈ 𝒜 l' → ((c.σ s : c.A) : K) ∈ F.G.pc l'
  xsR : ∀ i ∈ c.C.xs, ((c.σ (c.C.coord i) : c.A) : K) ∈ nonUnitsIn R
end

variable (k : Type u) [CommRing k]

def VarsAreMonomialOfModel : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V W : PointSpace k K'),
  X'.F.IsBlowupModel W → V ⊆ W → VarsAreMonomial F₀ X' V

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
