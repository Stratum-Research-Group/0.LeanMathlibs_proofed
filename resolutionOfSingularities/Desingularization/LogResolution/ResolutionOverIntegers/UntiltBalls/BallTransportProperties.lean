import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def NormLeRadiusOfConstantCoeffZero (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (g : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (ξ : WittVector p O),
    MvPowerSeries.constantCoeff g = 0 → IsOpenUnitBallPoint V ε ψ → IsDistinguished V ξ → untiltNorm V ξ (ψ g) ≤ ballRadius V ε

def ExistsAlgClosedPerfectUncountable (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (V : PerfectCompleteValuation p O),
    MonicPolynomialsHaveRoots V ∧ SeminormEqEvalZMod V ∧ Cardinal.aleph0 < Cardinal.mk (ResClasses V)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
