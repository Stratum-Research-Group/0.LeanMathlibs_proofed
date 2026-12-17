import Desingularization.LogResolution.StableChartRefinement.StableRefinements
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Henselization.HenselizationOverGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev normValuation (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Valuation Ω ℝ≥0 := NormedField.valuation

noncomputable abbrev adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range a)

def IsSmall (L : IntermediateField k Ω) : Prop :=
  max (Cardinal.mk L) Cardinal.aleph0 < Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring)

def IsSmallFiniteTypeOverGround (κ : Subfield Ω) (K : IntermediateField k Ω) : Prop := (∃ A, IsAffineModel κ (normValuation Ω) K A) ∧ IsSmall K

def IsValuedFunctionFieldOverGround (κ : Subfield Ω) (K : IntermediateField k Ω) : Prop := IsSmallFiniteTypeOverGround κ K ∧ ∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1

noncomputable def corank (κ : Subfield Ω) (K : IntermediateField k Ω) : ℕ :=
  (Algebra.trdeg κ (adjoin κ (K : Set Ω))).toNat - Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoin κ (K : Set Ω))) -
    Desingularization.residueTrdeg κ (Desingularization.restrict (normValuation Ω) (adjoin κ (K : Set Ω)))

def groundUnion (κ : Subfield Ω) {L : IntermediateField k Ω} (H : Finset L) : Set L := {f | (f : Ω) ∈ κ} ∪ ↑H

def IsLinkedThickChart (κ : Subfield Ω) {L : IntermediateField k Ω} (ϑ : L →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : L, (c : Ω) ∈ κ → ‖ϑ c - c‖ ≤ ρ) ∧ IsFull (normValuation Ω) ϑ.fieldRange ∧ C'.IsCenterOfFiniteType (movedGround κ ϑ)

def CorankPos (κ : Subfield Ω) (K : IntermediateField k Ω) : Prop := 0 < corank κ K

structure AutomorphismFamily (κ : Subfield Ω) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  g : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  apply_param_eq : ∀ i, g (a i) = a i
  hens_eq : g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ (normValuation Ω) (adjoinTuple K a) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ (normValuation Ω) (adjoinTuple K a)
  linked : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ

variable {κ : Subfield Ω} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

def AutomorphismFamily.MovesTo (Φ : AutomorphismFamily κ K a) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then Φ.g else Φ.g.symm) f)

def IsNear (P Q : K →ₐ[k] Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

def AutomorphismFamily.HasGroupLaw (Φ : AutomorphismFamily κ K a) : Prop := ∃ c : Fin N → K, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃, Φ.MovesTo true a' K.val Q₁ →
    Φ.MovesTo true a'' Q₁ Q₂ → Φ.MovesTo true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ → IsNear Q₂ Q₃

def AutomorphismFamily.IsResiduallyTrivial (Φ : AutomorphismFamily κ K a) : Prop := ∀ f ∈ K, f ≠ 0 → ‖Φ.g f - f‖ < ‖f‖

def AutomorphismFamily.IsTorusAction {j : ℕ} (Φ : AutomorphismFamily κ K a) (K₀ : IntermediateField k Ω) (T : Fin j → Ω) (i : Fin j) : Prop :=
  ∃ l : Fin N, (∀ f ∈ K₀, Φ.g f = f) ∧ ∀ i', Φ.g (T i') = if i' = i then T i' * (1 + a l) else T i'

def AutomorphismFamily.IsSemiInvariant (Φ : AutomorphismFamily κ K a) (z : Ω) : Prop := ∃ χ ∈ adjoin k (Set.range a), Φ.g z = z * χ

structure IsLargeHahnField (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop where
  triv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  ext : ∀ (L : IntermediateField k Ω), IsSmall L → ∀ σ : L →ₐ[k] Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField k Ω), IsSmall L → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple (normValuation Ω) L.val b r
  sm0 : IsSmall (⊥ : IntermediateField k Ω)

structure IsLargeHahnFieldOfCard (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (c : Cardinal.{u}) : Prop where
  extS : ∀ (L : Subfield Ω), Cardinal.mk L < c → ∀ σ : L →+* Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃+* Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gaussS : ∀ (L : IntermediateField k Ω), Cardinal.mk L < c → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple (normValuation Ω) L.val b r

end Desingularization.LogResolution.PushedBall
