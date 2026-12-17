import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PowerSeriesFlow
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsGaussPoint {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N : ℕ} (a : Fin N → Ω) (r : Fin N → ℝ≥0) : Prop :=
  (∀ i, w (a i) = r i) ∧ ∀ (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    w (Q (p.coeff d)) * ∏ i, r i ^ d i ≤ w (MvPolynomial.eval₂ (Q : K →+* Ω) a p)

def PreservesValuation {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) : Prop := ∀ f : K, w (Q f) = w (f : Ω)
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev adjoinFamily (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range a)

def sharpClosureOf (κ : Subfield Ω) (F : IntermediateField k Ω) : Set Ω := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (κ ⊓ F.toSubfield) F.toSubfield

structure IsometricAutFixing (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  g : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  apply_eq_self : ∀ i, g (a i) = a i
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

def IsometricAutFixing.PreservesSharpClosure (Φ : IsometricAutFixing K a) (κ : Subfield Ω) : Prop :=
  Φ.g '' sharpClosureOf κ (adjoinFamily K a) = sharpClosureOf κ (adjoinFamily K a) ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖Φ.g c - c‖ ≤ ρ
def IsometricAutFixing.IsConjugateAction (Φ : IsometricAutFixing K a) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then Φ.g else Φ.g.symm) f)
def IsNear (P Q : K →ₐ[k] Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖
def IsometricAutFixing.RespectsLaw (Φ : IsometricAutFixing K a) : Prop := ∃ c : Fin N → K, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussPoint (normValuation Ω) K.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃, Φ.IsConjugateAction true a' K.val Q₁ →
    Φ.IsConjugateAction true a'' Q₁ Q₂ → Φ.IsConjugateAction true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ → IsNear Q₂ Q₃
def IsometricAutFixing.IsTrivialOnGraded (Φ : IsometricAutFixing K a) : Prop := ∀ f ∈ K, f ≠ 0 → ‖Φ.g f - f‖ < ‖f‖

def IsTranslationAutomorphism (A : PowerSeriesFlow K) (z : Ω) (j : Fin N) (Φ : IsometricAutFixing K a) : Prop := IsFormalFlowAutomorphism (a := a) A z j Φ.g

structure IsCardinalSaturated (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (c : Cardinal.{u}) : Prop where
  extS : ∀ (L : Subfield Ω), Cardinal.mk L < c → ∀ σ : L →+* Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃+* Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gaussS : ∀ (L : IntermediateField k Ω), Cardinal.mk L < c → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussPoint (normValuation Ω) L.val b r

theorem mem_adjoinFamily (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinFamily K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
