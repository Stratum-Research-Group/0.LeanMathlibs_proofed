import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CorrespondsToBallPoint {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} (R₁ : Subalgebra k K')
    (ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})) (Q : UntiltPoint V k K' t)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : Prop :=
  Ideal.span {ψ (distinguishedPowerSeries π₀ h)} = Ideal.span {Q.ξ} ∧ R₁ ≤ Q.R ∧
  ∀ (r : R₁) (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = ι r →
    ∀ hQ : (r : K') ∈ Q.R, Q.η ⟨r, hQ⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ g))
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesEqUnitBallPoints [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (P : UntiltPoint V k K' t) (R₁ : Subalgebra k K'), P ∈ untiltTube X'.F X'.F.X → R₁ ∈ X'.F.X → IsCenter P R₁ →
  ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})),
    V.v π₀ < 1 ∧
    (∃ ψ₀, IsOpenUnitBallPoint V 0 ψ₀ ∧ CorrespondsToBallPoint R₁ ι P ψ₀) ∧
    (∀ Q, IsMove N? X' P Q true → ∃ ε ψ, IsOpenUnitBallPoint V ε ψ ∧ CorrespondsToBallPoint R₁ ι Q ψ) ∧
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ pointAndOpenMoves N? X' P, CorrespondsToBallPoint R₁ ι Q ψ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
