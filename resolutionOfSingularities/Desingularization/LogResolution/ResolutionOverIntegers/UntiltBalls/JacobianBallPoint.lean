import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def jacobianDet {n : ℕ} (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    WittVector p O :=
  Matrix.det (Matrix.of fun i k => MvPowerSeries.coeff (Finsupp.single k 1) (E i))

def ExistsBallPointOfDistLtJacobianSq (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (π₀ π₀' : O) (h h' u : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → V.v π₀' < 1 → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → IsUnit u →
    MvPowerSeries.subst E (distinguishedPowerSeries π₀ h) = u * distinguishedPowerSeries π₀' h' →
    ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ →
      ballRadius V ε < untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E) ^ 2 →
      ∃ (ε' : Fin n → O)
        (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        IsOpenUnitBallPoint V ε' ψ' ∧
        ballRadius V ε' * untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E) ≤ ballRadius V ε ∧
        Ideal.span {ψ' (distinguishedPowerSeries π₀' h')} = Ideal.span {ψ (distinguishedPowerSeries π₀ h)} ∧
        ∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}

def RadiusPowLeJacobianNorm (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (E Θ : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ ≤ 1 →
    (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) →
    (∀ i, MvPowerSeries.subst Θ (E i) -
        algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * MvPowerSeries.X i ∈
      Ideal.span {rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)}) →
    V.v ρ ^ n ≤ untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E)

def PowerSeriesQuotientDistinguishedIsLocal (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h g : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 →
    untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g) = 1 →
    ∃ w k : MvPowerSeries (Fin n) (WittVector p O), IsUnit w ∧ g = w + distinguishedPowerSeries π₀ h * k

def DivisorOfTeichmullerMulUnitNormConst (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ c : O) (h m m' w : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 → c ≠ 0 →
    IsUnit w →
    m * m' - algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * w ∈
      Ideal.span {distinguishedPowerSeries π₀ h} →
    ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m) =
          untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff m) ∧
      ∃ b : O, V.v b = untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m) ∧
        untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m - WittVector.teichmuller p b) < V.v b ∧
        untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h))
          (MvPowerSeries.constantCoeff m - WittVector.teichmuller p b) < V.v b

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
