import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def rescaleTeichmuller {n : ℕ} (ρ : Fin n → O) :
    MvPowerSeries (Fin n) (WittVector p O) →+* MvPowerSeries (Fin n) (WittVector p O) :=
  MvPowerSeries.rescale (fun i => WittVector.teichmuller p (ρ i))

def ExistsGenericPointLaurent (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (l : ℕ) (ι : Type u)
    (Fs : ι → (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 → Cardinal.mk ι < Cardinal.mk (ResClasses V) →
    ∃ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (γ : Fin l → Oˣ),
      IsOpenUnitBallPoint V ε ψ ∧ ballRadius V ε ≤ V.v ρ ∧
      ∀ i, untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
          ((Fs i).sum fun J g => ψ g * ((∏ k, (Units.map (WittVector.teichmuller p) (γ k)) ^ (J k) :
            (WittVector p O)ˣ) : WittVector p O)) =
        (Fs i).support.sup fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (Fs i J))

def JacDetSubstEqMul (n : ℕ) : Prop :=
  ∀ (E Θ : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
    (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) →
    jacobianDet (fun i => MvPowerSeries.subst Θ (E i)) = jacobianDet E * jacobianDet Θ

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
