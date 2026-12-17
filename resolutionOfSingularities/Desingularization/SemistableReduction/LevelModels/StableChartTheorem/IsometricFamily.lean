import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev normValuation (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Valuation Ω ℝ≥0 := NormedField.valuation

noncomputable abbrev adjoinRange (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range a)

def IsGaussTuple {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N : ℕ} (a : Fin N → Ω) (r : Fin N → ℝ≥0) : Prop :=
  (∀ i, normValuation Ω (a i) = r i) ∧ ∀ (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    normValuation Ω (Q (p.coeff d)) * ∏ i, r i ^ d i ≤ normValuation Ω (MvPolynomial.eval₂ (Q : K →+* Ω) a p)

def henselization (B : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) : Set Ω :=
  {z | ∃ (G : Polynomial Ω) (θ₀ θ : Ω), G.Monic ∧ (∀ i, G.coeff i ∈ localizationAtCenter (normValuation Ω) B) ∧ θ₀ ∈ localizationAtCenter (normValuation Ω) B ∧
    G.eval θ = 0 ∧ normValuation Ω ((derivative G).eval θ) = 1 ∧ normValuation Ω (θ - θ₀) < 1 ∧
    z ∈ localizationAtCenter (normValuation Ω) (B ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {θ})}

structure IsometricFamily (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  g : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖g z‖ = ‖z‖
  map_param : ∀ i, g (a i) = a i
  hens_eq : g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation Ω) (adjoinRange K a) = Desingularization.SemistableReduction.TerminalPresentations.henselization (normValuation Ω) (adjoinRange K a)

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

def IsometricFamily.IsTranslate (Φ : IsometricFamily K a) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then Φ.g else Φ.g.symm) f)

def IsNear (P Q : K →ₐ[k] Ω) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖

def IsometricFamily.IsGroupLaw (Φ : IsometricFamily K a) : Prop := ∃ c : Fin N → K, (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧
  ∀ a' a'' : Fin N → Ω, IsGaussTuple K.val (Fin.append a' a'') 1 → ∀ Q₁ Q₂ Q₃, Φ.IsTranslate true a' K.val Q₁ →
    Φ.IsTranslate true a'' Q₁ Q₂ → Φ.IsTranslate true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ → IsNear Q₂ Q₃

def IsometricFamily.IsTorus {j : ℕ} (Φ : IsometricFamily K a) (K₀ : IntermediateField k Ω) (T : Fin j → Ω) (i : Fin j) : Prop :=
  ∃ l : Fin N, (∀ f ∈ K₀, Φ.g f = f) ∧ ∀ i', Φ.g (T i') = if i' = i then T i' * (1 + a l) else T i'

def IsStableUnder (C : ValuationChart (normValuation Ω) K) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' henselization (C.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a)) = henselization (C.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ henselization (C.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a))

def ImagesHaveExtensionProperty (K₀ : IntermediateField k Ω) : Prop := ∀ Q : K₀ →ₐ[k] Ω, HasMonomialLocalUniformization (normValuation Ω) Q.fieldRange

end
end Desingularization.SemistableReduction.LevelSubrings
