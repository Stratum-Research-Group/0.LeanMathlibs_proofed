import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NoetherianJouanolouTrick
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

def adjoinInverse {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (A : Subalgebra Λ K) (h : K) : Subalgebra Λ K :=
  Algebra.adjoin Λ ((A : Set K) ∪ {h⁻¹})

noncomputable def chartCoordValue {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : BoundaryZariskiChart (k := Λ) (K := K) p π U) (l : Fin c.n) : K := ((c.σ (c.C.coord l) : c.A) : K)

def IsHomogeneousZariskiChart {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {U : PointSpace Λ K}
    (c : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) U) : Prop :=
  F.G.IsHomogeneous c.A ∧ ∃ (𝒜 : (Fin j → ℤ) → AddSubgroup c.S) (_ : GradedRing 𝒜) (wt : Fin c.n → Fin j → ℤ),
    (∀ i, c.C.coord i ∈ 𝒜 (wt i)) ∧ c.C.equation F.p ∈ 𝒜 0 ∧
    ∀ (l : Fin j → ℤ) (s : c.S), s ∈ 𝒜 l → ((c.σ s : c.A) : K) ∈ F.G.pc l

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
