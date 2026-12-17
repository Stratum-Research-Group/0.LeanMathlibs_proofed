import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalMonomialization.ChartHenselizationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def ContainsArtinSchreierExtension : Prop :=
  ∀ E L : IntermediateField k Ω, HasIsometricConjugates w E → E ≤ L → (∀ a ∈ L, IsSeparable E a) → E ≠ L →
    (∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a) →
    (∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1) →
    ∃ y ∈ L, y ∉ E ∧ y ^ p - y ∈ E

def ArtinSchreierTypeFourPoint : Prop :=
  ∀ (C F : IntermediateField k Ω) (T y : Ω), IsAlgClosed C → (F : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T⟯) →
    0 < valDist w T C → (∀ c ∈ C, w (T - c) ≠ valDist w T C) → y ∉ F → y ^ p - y ∈ F →
    ∃ y' : Ω, Desingularization.henselization w (C ⊔ k⟮y'⟯) = Desingularization.henselization w (F ⊔ k⟮y⟯) ∧ 0 < valDist w y' C ∧
      ∀ c ∈ C, w (y' - c) ≠ valDist w y' C

def HenselizationEqOfCloseApprox : Prop :=
  ∀ (C : IntermediateField k Ω) (T T' : Ω), IsAlgClosed C → T' ∈ Desingularization.henselization w (C ⊔ k⟮T⟯) →
    w (T' - T) < valDist w T C → Desingularization.henselization w (C ⊔ k⟮T'⟯) = Desingularization.henselization w (C ⊔ k⟮T⟯)

end Desingularization.LogResolution.LocalMonomialization
