import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageChartsOverPrimeField
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CompletionImageClosure
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

def SatisfiesChevalleyLemma {Ω : Type u} [NormedField Ω] (R : Subring Ω) : Prop :=
  ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ n

variable (k : Type u) [Field k]

def IsThickOfInvariantUnderEtaleBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → IsInvariantUnderEtaleBall η →
  Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.IsThick (overPrimeSubfield L)

def PreservesRingAndMonomialsOfClosure : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω) (C : LogRegularLocalRing η) (Rs : Subring Ω),
  IsIsometricEmbedding η P → IsImageField P L → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → C.HasMonomialDenominators S →
  (∀ z, ‖g z‖ = ‖z‖) → ApproxRepresents η P (fun i => a (e i)) p.τ g → (Rs : Set Ω) = P '' (C.R : Set K) → SatisfiesChevalleyLemma Rs →
  (∀ f ∈ C.R, g (P f) ∈ closure (localizationAtNormOne Rs a : Set Ω)) →
  (∀ i, g (P (C.x i)) / P (C.x i) ∈ closure (localizationAtNormOne Rs a : Set Ω)) → C.PreservesRingAndMonomials p.τ

def PreservesRingAndMonomialsOfHenselization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
  (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω) (C : LogRegularLocalRing η)
  (k' : Type u) [Field k'] [Algebra k' Ω] (κ : Subfield Ω) (R' : Subalgebra k' Ω),
  IsIsometricEmbedding η P → IsImageField P L → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → C.HasMonomialDenominators S →
  (∀ z, ‖g z‖ = ‖z‖) → ApproxRepresents η P (fun i => a (e i)) p.τ g → (R' : Set Ω) = P '' (C.R : Set K) → (∀ c ∈ κ, c ∈ R') →
  SatisfiesChevalleyLemma R'.toSubring → IsNoetherianRing (centerSubring (normValuation Ω) (R' ⊔ Algebra.adjoin k' (Set.range a))) →
  g '' localHenselizationOver κ (normValuation Ω) (R' ⊔ Algebra.adjoin k' (Set.range a)) ⊆ localHenselizationOver κ (normValuation Ω) (R' ⊔ Algebra.adjoin k' (Set.range a)) →
  (∀ i, g (P (C.x i)) / P (C.x i) ∈ localHenselizationOver κ (normValuation Ω) (R' ⊔ Algebra.adjoin k' (Set.range a))) → C.PreservesRingAndMonomials p.τ

end Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
