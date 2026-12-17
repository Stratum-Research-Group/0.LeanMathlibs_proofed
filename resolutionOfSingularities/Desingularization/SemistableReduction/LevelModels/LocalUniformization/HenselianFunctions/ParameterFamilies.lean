import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationAtlas
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev normValuation (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Valuation Ω ℝ≥0 := NormedField.valuation

noncomputable abbrev adjoinParams (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range a)

structure ParameterFamily (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  g : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  map_param : ∀ i, g (a i) = a i
  hens_eq : g '' henselization (normValuation Ω) (adjoinParams K a) = henselization (normValuation Ω) (adjoinParams K a)

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

def ParameterFamily.IsTranslate (Φ : ParameterFamily K a) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then Φ.g else Φ.g.symm) f)

def IsClose (P Q : K →ₐ[k] Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

def ParameterFamily.HasGroupLaw (Φ : ParameterFamily K a) : Prop := ∃ c : Fin N → K, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃, Φ.IsTranslate true a' K.val Q₁ →
    Φ.IsTranslate true a'' Q₁ Q₂ → Φ.IsTranslate true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ → IsClose Q₂ Q₃

def ParameterFamily.ActsTriviallyOnGraded (Φ : ParameterFamily K a) : Prop := ∀ f ∈ K, f ≠ 0 → ‖Φ.g f - f‖ < ‖f‖

def ParameterFamily.IsTorusAction {j : ℕ} (Φ : ParameterFamily K a) (K₀ : IntermediateField k Ω) (T : Fin j → Ω) (i : Fin j) : Prop :=
  ∃ l : Fin N, (∀ f ∈ K₀, Φ.g f = f) ∧ ∀ i', Φ.g (T i') = if i' = i then T i' * (1 + a l) else T i'

def ParameterFamily.IsSemiInvariant (Φ : ParameterFamily K a) (z : Ω) : Prop := ∃ χ ∈ adjoin k (Set.range a), Φ.g z = z * χ

structure IsLargeExtension (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop where
  ground : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))
  ext : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ σ : L →ₐ[k] Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple (normValuation Ω) L.val b r

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
