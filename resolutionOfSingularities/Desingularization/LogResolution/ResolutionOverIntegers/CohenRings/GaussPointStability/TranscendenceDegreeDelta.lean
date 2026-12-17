import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def DeltaAtConstantOverParameterLocus : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A B : Subalgebra Λ K), A.FG → IsFractionField A → B.FG → IsFractionField B →
  ∀ R ∈ spec A, ∀ R' ∈ spec B, (p : K) ∈ nonUnitsIn R → (∀ i, algebraMap Λ K (t i) ∈ nonUnitsIn R) →
    (p : K) ∈ nonUnitsIn R' → (∀ i, algebraMap Λ K (t i) ∈ nonUnitsIn R') → ∀ n : ℕ,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R n → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R' n

def DeltaSuccOverSimpleTranscendental : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K' K'' : Type u) [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Field K''] [Algebra Λ K'']
    [FaithfulSMul Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K''] (T : K''), Transcendental K' T →
    IntermediateField.adjoin K' {T} = ⊤ →
  ∀ (A : Subalgebra Λ K') (B : Subalgebra Λ K''), A.FG → IsFractionField A → B.FG → IsFractionField B →
  ∀ R ∈ spec A, ∀ R' ∈ spec B, (p : K') ∈ nonUnitsIn R → (∀ i, algebraMap Λ K' (t i) ∈ nonUnitsIn R) →
    (p : K'') ∈ nonUnitsIn R' → (∀ i, algebraMap Λ K'' (t i) ∈ nonUnitsIn R') → ∀ n : ℕ,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R' (n + 1) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R n

def DeltaAtEqTrdegFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K), A.FG → IsFractionField A →
  ∀ R ∈ spec A, (p : K) ∈ nonUnitsIn R → (∀ i, algebraMap Λ K (t i) ∈ nonUnitsIn R) →
    ∃ n : ℕ, Algebra.trdeg Λ K = n ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (n + 1 + m + ee)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
