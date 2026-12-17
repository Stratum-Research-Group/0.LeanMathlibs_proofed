import Desingularization.SemistableReduction.StableCharts.ToricRefinement
import Desingularization.SemistableReduction.StableCharts.ChartAtlas
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev normValuation (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Valuation Ω ℝ≥0 := NormedField.valuation

noncomputable abbrev adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range a)

structure IsometricFamily (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  g : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  apply_param : ∀ i, g (a i) = a i
  hens_eq : g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) = Desingularization.henselization (normValuation Ω) (adjoinTuple K a)

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

def IsometricFamily.Moves (Φ : IsometricFamily K a) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then Φ.g else Φ.g.symm) f)

def IsNear (P Q : K →ₐ[k] Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

def IsometricFamily.IsGroupLaw (Φ : IsometricFamily K a) : Prop := ∃ c : Fin N → K, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃, Φ.Moves true a' K.val Q₁ →
    Φ.Moves true a'' Q₁ Q₂ → Φ.Moves true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ → IsNear Q₂ Q₃

def IsometricFamily.IsGradedTrivial (Φ : IsometricFamily K a) : Prop := ∀ f ∈ K, f ≠ 0 → ‖Φ.g f - f‖ < ‖f‖

def IsometricFamily.IsTorus {j : ℕ} (Φ : IsometricFamily K a) (K₀ : IntermediateField k Ω) (T : Fin j → Ω) (i : Fin j) : Prop :=
  ∃ l : Fin N, (∀ f ∈ K₀, Φ.g f = f) ∧ ∀ i', Φ.g (T i') = if i' = i then T i' * (1 + a l) else T i'

def IsometricFamily.MulByParameterField (Φ : IsometricFamily K a) (z : Ω) : Prop := ∃ χ ∈ adjoin k (Set.range a), Φ.g z = z * χ

structure LargeField (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop where
  triv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  ext : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ σ : L →ₐ[k] Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple (normValuation Ω) L.val b r

end Desingularization.SemistableReduction.FormalFlows
