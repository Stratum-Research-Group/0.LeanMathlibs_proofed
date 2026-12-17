import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.sequenceResidual (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s₀ : ℕ) (c : ℕ → K) (n : ℕ → Fin r → ℤ) (m : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  π * ∏ l ∈ Finset.range m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c l) (n l) ^ (s₀ + 1 - l)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupSequence (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s₀ : ℕ) (c : ℕ → K) (n : ℕ → Fin r → ℤ) :
    ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  | 0 => R
  | m + 1 => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart (centreBlowupSequence R π s₀ c n m) (_root_.Desingularization.FunctorialResolution.LaurentCharts.sequenceResidual π s₀ c n m) (s₀ + 1 - m) (c m) (n m)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (πres : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Fin (s + 1) → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  fun i => {Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e πres i}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (πres : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (cπ : K) (nπ : Fin r → ℤ)
    (τ : Fin r → K) (b : ℕ) : Prop :=
  Algebra.FiniteType k R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R ≤ R ∧ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R πres e ∧
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R πres P ≤ b) ∧
    cπ ≠ 0 ∧ (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧ (∃ Q ∈ R, (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = πres * Q) ∧
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e πres i) ≤ P)) ∧
    (∀ D, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Finset.univ

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStep : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ}
    (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (πres : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (b : ℕ),
    2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e πres cπ nπ τ b →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, hg⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R πres b →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R πres b c n) (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (single n c)) (πres * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ b)
        cπ nπ τ (b - 1)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IteratedInversionOfCentreSequenceEnd : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ}
    (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (πres : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (b : ℕ),
    b ≤ 1 → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e πres cπ nπ τ b → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e πres) cπ nπ τ Finset.univ (fun _ => ∅)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStart : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ)
    (τ : Fin r → K) (b : ℕ),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant R cπ nπ τ → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R ≤ R → (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R (single nπ cπ) P ≤ b) →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R (Fin.elim0 : Fin 0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (single nπ cπ) cπ nπ τ b

def _root_.Desingularization.FunctorialResolution.LaurentCharts.DivisorBranchCountBounded : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R]
    (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), ∃ b : ℕ, ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ b

end

end Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
