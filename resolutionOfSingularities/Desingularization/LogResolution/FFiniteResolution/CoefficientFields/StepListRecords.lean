import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def RecordHasMonomialFrobeniusExpansion (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.c ∈ rc.Sp.ambientSubring ∧ rc.b ∈ rc.Sp.ambientSubring ∧
  ∃ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω),
    IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) ψ0 ∧
    (∀ i, uu i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
    Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧
    (∀ k i, (Pk k).coeff i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ (∀ k, (Pk k).natDegree < p ^ rc.j) ∧
    (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
    (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun j => σ.Ψ j * (rc.c + rc.b * z) ^ j)
        (ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z *
          (z ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ^ k)) ∧
    ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j))).eval
        ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) = 0 ∨
      IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) ((Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j))).eval
        ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j))

def RecordHasMonomialDominantExpansion (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  rc.c ∈ rc.Sp.ambientSubring ∧
  ∃ (psc : ℕ → Ω) (J j0 : ℕ), j0 ≤ J ∧
    (∀ j, ValuationHasSum w (fun i => ((i.choose j : ℕ) : Ω) * σ.Ψ i * rc.c ^ (i - j)) (psc j)) ∧
    (∀ j, j ≤ J → psc j = 0 ∨ IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) (psc j)) ∧ psc j0 ≠ 0 ∧
    (∀ j, J < j → ∃ g : Fin (J + 1) → Ω, (∀ i, g i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ psc j = ∑ i, g i * psc i) ∧
    ∀ j, j ≤ J → psc j ≠ 0 → ∃ (v : Ω) (N : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ),
      v ∈ adicCompletion w rc.Sp.ambientSubring ∧ v ≠ 0 ∧ v⁻¹ ∈ adicCompletion w rc.Sp.ambientSubring ∧
      psc j * (σ.U - rc.c) ^ j = psc j0 * (σ.U - rc.c) ^ j0 * v * (∏ k, rc.xn k ^ N k) * rc.ζ ^ B

def TwistedCaseListConditions (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  ExchangeStepDataWithRecord p w σ j a rc ∧ RecordHasMonomialFrobeniusExpansion p w σ rc

def MonomialCaseListConditions (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  RamifiedStepDataWithRecord p w σ j a rc ∧ RecordHasMonomialDominantExpansion p w σ rc

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def TwistedCaseListRecordExists : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω),
    IsPrepared p w σ.toUniformizationState j a → ¬ IsRamifiedCase p w σ →
    ∃ rc : StepRecord p w σ.toUniformizationState, TwistedCaseListConditions p w σ j a rc ∧ HassePreservingTwistNearId p w σ rc

def TwistedCaseSuccessorOfList : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), IsPrepared p w σ.toUniformizationState j a → ¬ IsRamifiedCase p w σ →
    TwistedCaseListConditions p w σ j a rc → HassePreservingTwistNearId p w σ rc →
    ∃ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, IsExchangeStepFull p w σ σ' rc ∧ σ'.potential * (p ^ j : ℕ) ≤ σ.potential

end

variable {p}

theorem existsExchangeStepFullOverField_of_listRecord (hD : TwistedCaseListRecordExists.{u} p) (hN : TwistedCaseSuccessorOfList.{u} p) : ExistsExchangeStepFullOverField.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hn
  refine (hD Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hn).elim fun rc hrc => ?_
  refine (hN Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a rc hP hn hrc.1 hrc.2).elim fun σ' h' => ?_
  exact ⟨σ', rc, h'.1, hrc.1.1.1.2.1, hrc.1.1.1.2.2.1, h'.2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def WeierstrassFrobeniusDivision : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a c b : Ω)
    (S : CoordinateChart p w σ.κ σ.l), IsPrepared p w σ.toUniformizationState j a → ¬ IsRamifiedCase p w σ → RefinesMonomially p w σ.ch S →
    c ∈ S.ambientSubring → b ∈ S.ambientSubring → (a - c ^ p ^ j) / b ^ p ^ j ∈ S.ambientSubring → b ≠ 0 → w b < 1 → w b = w (σ.U - c) →
    infDist w σ.U σ.l ≤ w b → w b ^ p ^ j * w (σ.U ^ p ^ j - a) < (infDist w σ.U σ.l ^ p ^ j) ^ 2 →
    ∀ φ : ℕ → Ω, (∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k) (φ k)) →
    ∀ m : ℕ, φ m ≠ 0 → IsMonomialInCompletion w S.ambientSubring (S.boundary p w) (φ m) → (∀ k, ∃ g ∈ adicCompletion w S.ambientSubring, φ k = g * φ m) →
    ∃ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω),
      ψ0 ∈ adicCompletion w S.ambientSubring ∧ ψ0 ≠ 0 ∧ IsMonomialInCompletion w S.ambientSubring (S.boundary p w) ψ0 ∧
      (∀ i, uu i ∈ adicCompletion w S.ambientSubring) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
      Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧
      (∀ k i, (Pk k).coeff i ∈ adicCompletion w S.ambientSubring) ∧ (∀ k, (Pk k).natDegree < p ^ j) ∧
      (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
      (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
        ValuationHasSum w (fun j' => σ.Ψ j' * (c + b * z) ^ j')
          (ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z *
            (z ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) ^ k))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
