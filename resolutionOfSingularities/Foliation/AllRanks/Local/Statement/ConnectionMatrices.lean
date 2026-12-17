import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting
namespace Foliation.AllRanks.Local.Statement end Foliation.AllRanks.Local.Statement

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def _root_.Foliation.AllRanks.Local.Statement.IsIntegralMatrix {m n : Type} (A : Matrix m n Ω) : Prop := ∀ i j, ‖A i j‖ ≤ 1

def _root_.Foliation.AllRanks.Local.Statement.IsSmallMatrix {m n : Type} (A : Matrix m n Ω) : Prop := ∀ i j, ‖A i j‖ < 1

def _root_.Foliation.AllRanks.Local.Statement.entrywiseDeriv {m n : Type} (D : Derivation k Ω Ω) (A : Matrix m n Ω) : Matrix m n Ω := fun i j => D (A i j)

noncomputable def _root_.Foliation.AllRanks.Local.Statement.gaugeTransform {n : Type} [Fintype n] [DecidableEq n] (D : Derivation k Ω Ω) (B P : Matrix n n Ω) :
    Matrix n n Ω := (Statement.entrywiseDeriv D P + P * B) * P⁻¹

def _root_.Foliation.AllRanks.Local.Statement.IsAdmissibleLevel {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k Ω Ω) (s : ℝ) : Prop :=
  D ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ s ∈ divisibleValueGroup K ∧
    ((s : EReal) < derivationOrder D ∨ ((s : EReal) = derivationOrder D ∧ derivationOrder D < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a)))

def _root_.Foliation.AllRanks.Local.Statement.ResidualSylvesterInjective {m n : Type} [Fintype m] [Fintype n] (A₁ : Matrix m m Ω) (A₂ : Matrix n n Ω) : Prop :=
  ∀ C : Matrix n m Ω, Statement.IsIntegralMatrix C → Statement.IsSmallMatrix (C * A₁ - A₂ * C) → Statement.IsSmallMatrix C

def _root_.Foliation.AllRanks.Local.Statement.TwistedSylvesterSurjective (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (s : ℝ), Statement.IsAdmissibleLevel F D s →
  ∀ (d₁ d₂ : ℕ) (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω),
    Statement.IsIntegralMatrix A₁ → Statement.IsIntegralMatrix A₂ → Statement.ResidualSylvesterInjective A₁ A₂ →
    ∀ B : Matrix (Fin d₂) (Fin d₁) Ω, Statement.IsIntegralMatrix B →
      ∃ C : Matrix (Fin d₂) (Fin d₁) Ω, Statement.IsIntegralMatrix C ∧ F.valuePow (-s) • Statement.entrywiseDeriv D C + C * A₁ - A₂ * C = B

def _root_.Foliation.AllRanks.Local.Statement.RiccatiUniqueSmallSolution (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (s : ℝ), Statement.IsAdmissibleLevel F D s →
  ∀ (d₁ d₂ : ℕ) (A₁₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₁₂ : Matrix (Fin d₁) (Fin d₂) Ω)
    (A₂₁ : Matrix (Fin d₂) (Fin d₁) Ω) (A₂₂ : Matrix (Fin d₂) (Fin d₂) Ω),
    Statement.IsIntegralMatrix A₁₁ → Statement.IsIntegralMatrix A₂₂ → Statement.IsSmallMatrix A₁₂ → Statement.IsSmallMatrix A₂₁ → Statement.ResidualSylvesterInjective A₁₁ A₂₂ →
    ∃! C : Matrix (Fin d₂) (Fin d₁) Ω, Statement.IsSmallMatrix C ∧
      F.valuePow (-s) • Statement.entrywiseDeriv D C + C * A₁₁ - A₂₂ * C = -A₂₁ + C * A₁₂ * C

def _root_.Foliation.AllRanks.Local.Statement.IsGaloisStableLattice (K : IntermediateField k Ω) {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n Ω) : Prop :=
  ∀ σ ∈ decompositionGroup K, ∀ P' : Matrix n n Ω, (∀ i j, ContinuousExtensionMapsTo K σ (P i j) (P' i j)) → Statement.IsIntegralMatrix (P' * P⁻¹)

def _root_.Foliation.AllRanks.Local.Statement.IsGradedLattice {n Ξ : Type} [Fintype n] [DecidableEq n] [DecidableEq Ξ] (deg : n → Ξ) (P : Matrix n n Ω) : Prop :=
  ∀ χ : Ξ, Statement.IsIntegralMatrix (P * Matrix.diagonal (fun l => if deg l = χ then (1 : Ω) else 0) * P⁻¹)

def _root_.Foliation.AllRanks.Local.Statement.StableLatticeHasHomogeneousBasis (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (q : ℕ) (Ξ : Type) [DecidableEq Ξ] (deg : Fin q → Ξ) (P : Matrix (Fin q) (Fin q) Ω),
    IsUnit P.det → Statement.IsGaloisStableLattice K P → Statement.IsGradedLattice deg P →
    ∃ (T : Matrix (Fin q) (Fin q) Ω) (lam : Fin q → ℝ), IsUnit T.det ∧ (∀ i l, T i l ∈ henselizationField K) ∧
      (∀ i, ∃ χ : Ξ, ∀ l, deg l ≠ χ → T i l = 0) ∧ (∀ i, lam i ∈ divisibleValueGroup K) ∧
      Statement.IsIntegralMatrix (Matrix.diagonal (fun i => F.valuePow (lam i)) * T * P⁻¹) ∧
      Statement.IsIntegralMatrix (P * (Matrix.diagonal (fun i => F.valuePow (lam i)) * T)⁻¹)

def _root_.Foliation.AllRanks.Local.Statement.ExistsStableLatticeForFlatConnection (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ q : ℕ) (Ξ : Type) [AddCommGroup Ξ] [DecidableEq Ξ] (deg : Fin q → Ξ) (χ : Fin ρ → Ξ)
    (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (c : Fin ρ → Fin ρ → Fin ρ → Ω)
    (B : Fin ρ → Matrix (Fin q) (Fin q) Ω),
    (∀ j, gam j ∈ divisibleValueGroup K ∧ D0 j ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ 0 ≤ derivationOrder (F.valuePow (gam j) • D0 j) ∧ (χ j ≠ 0 → D0 j = 0)) →
    (∀ j, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 j h) (D0 j h')) →
    (∀ i j l, ‖c i j l‖ ≤ 1) →
    (∀ i j, ⁅F.valuePow (gam i) • D0 i, F.valuePow (gam j) • D0 j⁆ = ∑ l, c i j l • (F.valuePow (gam l) • D0 l)) →
    (∀ i j, Statement.entrywiseDeriv (F.valuePow (gam i) • D0 i) (B j) - Statement.entrywiseDeriv (F.valuePow (gam j) • D0 j) (B i) + B j * B i - B i * B j =
      ∑ l, c i j l • B l) →
    (∀ j l l', F.valuePow (-(gam j)) * B j l l' ∈ completionIn K) →
    (∀ j l l', deg l' ≠ deg l + χ j → B j l l' = 0) →
    (∀ j, ∃ T : Matrix (Fin q) (Fin q) Ω, IsUnit T.det ∧ Statement.IsIntegralMatrix (Statement.gaugeTransform (F.valuePow (gam j) • D0 j) (B j) T)) →
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ Statement.IsGaloisStableLattice K P ∧ Statement.IsGradedLattice deg P ∧
      ∀ j, Statement.IsIntegralMatrix (Statement.gaugeTransform (F.valuePow (gam j) • D0 j) (B j) P)

def _root_.Foliation.AllRanks.Local.Statement.TwistedSylvesterPreservesValue (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (s : ℝ), Statement.IsAdmissibleLevel F D s →
  ∀ (d₁ d₂ : ℕ) (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω),
    Statement.IsIntegralMatrix A₁ → Statement.IsIntegralMatrix A₂ → Statement.ResidualSylvesterInjective A₁ A₂ →
    ∀ (C : Matrix (Fin d₂) (Fin d₁) Ω) (c : Ω), c ≠ 0 →
      (Statement.IsIntegralMatrix (c • (F.valuePow (-s) • Statement.entrywiseDeriv D C + C * A₁ - A₂ * C)) ↔ Statement.IsIntegralMatrix (c • C)) ∧
      (Statement.IsSmallMatrix (c • (F.valuePow (-s) • Statement.entrywiseDeriv D C + C * A₁ - A₂ * C)) ↔ Statement.IsSmallMatrix (c • C))

end Foliation.AllRanks.Local.GoodLocus
