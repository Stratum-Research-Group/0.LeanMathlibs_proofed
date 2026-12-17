import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageChartsOverPrimeField
open scoped BigOperators NNReal
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

universe u

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {κg : Subfield Ω}

def IsometriesExtendToAutomorphisms (c : Cardinal.{u}) (Ω : Type u) [NormedField Ω] : Prop :=
  ∀ (L : Subfield Ω), Cardinal.mk L < c → ∀ σ : L →+* Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃+* Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z

variable {L : IntermediateField (⊥ : Subfield Ω) Ω} {N : ℕ}

def IsMovedBy (g : Ω ≃+* Ω) (a : Fin N → Ω) (b : Bool) (a' : Fin N → Ω) (Q Q' : L →+* Ω) : Prop :=
  ∃ j : Ω ≃+* Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : L, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : L, Q' f = j ((if b then g else g.symm) f)

def IsClose (P Q : L →+* Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

def SatisfiesGroupLaw (g : Ω ≃+* Ω) (L : IntermediateField (⊥ : Subfield Ω) Ω) (a : Fin N → Ω) : Prop :=
  ∃ c : Fin N → L, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃ : L →+* Ω,
    IsMovedBy g a true a' L.val.toRingHom Q₁ → IsMovedBy g a true a'' Q₁ Q₂ →
    IsMovedBy g a true (fun i => a' i + a'' i + c i * a' i * a'' i) L.val.toRingHom Q₃ → IsClose Q₂ Q₃

structure SharpFamily (κ : Subfield Ω) (L : IntermediateField (⊥ : Subfield Ω) Ω) (a : Fin N → Ω) where
  g : Ω ≃+* Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  map_params : ∀ i, g (a i) = a i
  linked : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ
  hens_eq : g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure κ (adjoinTuple L a).toSubfield = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure κ (adjoinTuple L a).toSubfield
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
