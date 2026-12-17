import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TwistFactor
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftAndIntegerChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpenBallLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem exists_homogeneous_decomposition {l : ℕ} (G : TorusGrading k K' l) {A : Subalgebra k K'} (hA : G.IsHomogeneous A) {b : K'} (hb : b ∈ A) :
    ∃ β : (Fin l → ℤ) →₀ K', (∀ n, β n ∈ G.pc n ∧ β n ∈ A) ∧ b = β.sum (fun _ y => y) := by
  classical
  have hb' : b ∈ ⨆ n, G.pc n ⊓ Subalgebra.toSubmodule A := hA hb
  refine Submodule.iSup_induction (fun n => G.pc n ⊓ Subalgebra.toSubmodule A)
    (motive := fun x => ∃ β : (Fin l → ℤ) →₀ K', (∀ n, β n ∈ G.pc n ∧ β n ∈ A) ∧ x = β.sum (fun _ y => y))
    hb' ?_ ?_ ?_
  · intro n x hx
    refine ⟨Finsupp.single n x, fun m => ?_, by rw [Finsupp.sum_single_index rfl]⟩
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact ⟨hx.1, hx.2⟩
    · exact ⟨Submodule.zero_mem _, zero_mem _⟩
  · exact ⟨0, fun n => ⟨Submodule.zero_mem _, zero_mem _⟩, by simp⟩
  · rintro x y ⟨β₁, h₁, rfl⟩ ⟨β₂, h₂, rfl⟩
    refine ⟨β₁ + β₂, fun n => ⟨Submodule.add_mem _ (h₁ n).1 (h₂ n).1, add_mem (h₁ n).2 (h₂ n).2⟩, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

theorem sum_eq_add_sum_erase {ι M : Type*} [AddCommMonoid M] [DecidableEq ι] (s : Finset ι) (g : ι → M) (a : ι)
    (h : a ∉ s → g a = 0) : ∑ i ∈ s, g i = g a + ∑ i ∈ s.erase a, g i := by
  by_cases ha : a ∈ s
  · exact (Finset.add_sum_erase s g ha).symm
  · rw [h ha, zero_add, Finset.erase_eq_of_notMem ha]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation
