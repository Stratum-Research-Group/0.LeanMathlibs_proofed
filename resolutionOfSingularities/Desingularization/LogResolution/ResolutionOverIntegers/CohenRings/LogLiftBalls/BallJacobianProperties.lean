import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsUniqueBallPreimage (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (π₀ π₀' : O) (h h' u : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → V.v π₀' < 1 → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → IsUnit u →
    MvPowerSeries.subst E (distinguishedPowerSeries π₀ h) = u * distinguishedPowerSeries π₀' h' →
    ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ →
      ballRadius V ε < untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E) ^ 2 →
      ∃ (ε' : Fin n → O) (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        IsOpenUnitBallPoint V ε' ψ' ∧
        ballRadius V ε' * untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E) ≤ ballRadius V ε ∧
        Ideal.span {ψ' (distinguishedPowerSeries π₀' h')} = Ideal.span {ψ (distinguishedPowerSeries π₀ h)} ∧
        (∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}) ∧
        ∀ (ε'' : Fin n → O)
          (ψ'' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint V ε'' ψ'' →
          ballRadius V ε'' < untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E) →
          Ideal.span {ψ'' (distinguishedPowerSeries π₀' h')} = Ideal.span {ψ (distinguishedPowerSeries π₀ h)} →
          (∀ i, ψ'' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}) →
          ∀ k, WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}

def JacobianDetIsIntrinsic (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] : Prop :=
  ∀ (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C'), ∃ D : S',
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) →
      jacobianDet E = j' D

def NormLeBallRadiusOfConstantCoeffZero (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (g : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (ξ : WittVector p O),
    MvPowerSeries.constantCoeff g = 0 → IsOpenUnitBallPoint V ε ψ → IsDistinguished V ξ → untiltNorm V ξ (ψ g) ≤ ballRadius V ε
end

def ExistsAlgClosedPerfectValuationField (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (Λ : Type u) : Prop :=
  ∃ (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (V : PerfectCompleteValuation p O),
    MonicPolynomialsHaveRoots V ∧ BoundedSeminormsArePullbacks V κ ∧ Cardinal.mk Λ < Cardinal.mk (ResClasses V)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
