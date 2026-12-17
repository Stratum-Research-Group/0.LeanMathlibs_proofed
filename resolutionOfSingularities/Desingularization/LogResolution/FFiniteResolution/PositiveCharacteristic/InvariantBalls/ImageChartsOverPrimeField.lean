import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
open scoped BigOperators NNReal
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def overPrimeSubfield (L : IntermediateField k Ω) : IntermediateField (⊥ : Subfield Ω) Ω :=
  Subfield.toIntermediateField L.toSubfield fun x => (bot_le : (⊥ : Subfield Ω) ≤ L.toSubfield) x.2

def IsLinkedOnGround (k : Type u) [Field k] [Algebra k Ω] (g : Ω ≃+* Ω) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : k, ‖g (algebraMap k Ω c) - algebraMap k Ω c‖ ≤ ρ

def ApproxRepresents (η : SeminormPoint k K) (P : K →ₐ[k] Ω) {σ : Type} (a : σ → Ω) (τ : K → MvPowerSeries σ K) (g : Ω ≃+* Ω) : Prop :=
  ∀ (f : K) (ε : ℝ), 0 < ε → ∃ N Q : MvPolynomial σ K, MvPolynomial.coeff 0 Q = 1 ∧
    (∀ d, η.v (coeff d (τ f * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K))) ≤ ε) ∧
    ‖g (P f) * MvPolynomial.eval₂ (P : K →+* Ω) a Q - MvPolynomial.eval₂ (P : K →+* Ω) a N‖ ≤ ε

def IsThick {F : Type u} [Field F] [Algebra F Ω] (L : IntermediateField F Ω) : Prop :=
  Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar Ω) (Desingularization.restrict (normValuation Ω) L)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def LocalUniformizationAtThickImagesOfDimLE (n : ℕ) : Prop := ∀ {Ω : Type u} [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω],
  (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) → (∀ m, Desingularization.LogResolution.FFiniteRings.PDegree.LocalUniformizationThickOfDimLE k m) →
  ∀ K₀ : IntermediateField k Ω, Algebra.EssFiniteType k K₀ → Algebra.trdeg k K₀ ≤ n →
    ∀ Q : overPrimeSubfield K₀ →ₐ[(⊥ : Subfield Ω)] Ω, IsThick Q.fieldRange → HasLocalMonomialization κg (normValuation Ω) Q.fieldRange

section
variable {Ω : Type u} [NormedField Ω]

def primeSubfieldAlgEquiv (g : Ω ≃+* Ω) : Ω ≃ₐ[(⊥ : Subfield Ω)] Ω :=
  AlgEquiv.ofRingEquiv (f := g) fun x =>
    (bot_le : (⊥ : Subfield Ω) ≤ (g : Ω →+* Ω).eqLocusField (RingHom.id Ω)) x.2
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
