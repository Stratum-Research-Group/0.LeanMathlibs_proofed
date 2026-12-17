import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalMonomialization.LocalMonomialization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsTrivialOn : Prop := ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1

variable {k Ω} in
def IsInClosure (F : IntermediateField k Ω) (a : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε

variable {k Ω} in
def IsTypeFour (C : IntermediateField k Ω) (T : Ω) : Prop :=
  0 < LocalMonomialization.valDist w T C ∧ ∀ c ∈ C, w (T - c) ≠ LocalMonomialization.valDist w T C

def HenselizationBasicProperties : Prop :=
  ∀ F : IntermediateField k Ω, (∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F) ∧
    (F : Set Ω) ⊆ Desingularization.henselization w F ∧
    (∀ L : IntermediateField k Ω, (L : Set Ω) ⊆ Desingularization.henselization w F → Desingularization.henselization w L ⊆ Desingularization.henselization w F) ∧
    (∀ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F →
      IsImmediate w F E ∧ Desingularization.henselization w E = E ∧ ∀ T, LocalMonomialization.valDist w T E = LocalMonomialization.valDist w T F)

def NewtonPolygonRootCount : Prop :=
  ∀ (G : Polynomial Ω) (ρ : ℝ≥0) (n : ℕ), G ≠ 0 → 0 < ρ →
    (∀ i, w (G.coeff i) * ρ ^ i ≤ w (G.coeff n) * ρ ^ n) →
    ((∀ i, n < i → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ ≤ ρ).card = n) ∧
    ((∀ i, i < n → w (G.coeff i) * ρ ^ i < w (G.coeff n) * ρ ^ n) →
      (G.roots.filter fun τ => w τ < ρ).card = n)

def HenselizationHasIsometricConjugates : Prop := ∀ F E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F → HasIsometricConjugates w E

def IsometricConjugatesHenselianUp : Prop :=
  ∀ F : IntermediateField k Ω, HasIsometricConjugates w F →
    Desingularization.henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → HasIsometricConjugates w L

def KrasnerLemma : Prop :=
  ∀ (F L : IntermediateField k Ω) (a b : Ω), F ≤ L → HasIsometricConjugates w L → IsSeparable F a → b ∈ L →
    (∀ a', aeval a' (minpoly F a) = 0 → a' ≠ a → w (a - b) < w (a - a')) → a ∈ L

def HenselNewtonOneVariable : Prop :=
  (∀ (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω),
    (∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ Desingularization.henselization w F →
    w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
    ∃ θ ∈ Desingularization.henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀)) ∧
  ∀ (G : Polynomial Ω) (θ θ' : Ω), (∀ i, w (G.coeff i) ≤ 1) → w θ ≤ 1 → G.eval θ = 0 → G.eval θ' = 0 →
    w (θ' - θ) < w ((derivative G).eval θ) → θ' = θ

def RatRankResTrdegProperties : Prop :=
  ∀ l K : IntermediateField k Ω, l ≤ K →
    ((∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) → SameRatRankResTrdeg w l K) ∧
    (Algebra.EssFiniteType k K → Desingularization.rationalRank (Desingularization.restrict w l) ≤ Desingularization.rationalRank (Desingularization.restrict w K) ∧
      Desingularization.residueTrdeg k (Desingularization.restrict w l) ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K)) ∧
    (Algebra.EssFiniteType k K → SameRatRankResTrdeg w l K →
      ∀ a, IsIntegral K a → a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a)

def ExistsDerivationByCoordinate : Prop :=
  ∀ (C F : IntermediateField k Ω) (T : Ω), IsAlgClosed C → (F : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T⟯) →
    0 < LocalMonomialization.valDist w T C → ∃ D : Derivation k F Ω, (∀ a : F, (a : Ω) ∈ C → D a = 0) ∧
      (∀ a : F, (a : Ω) = T → D a = 1) ∧ (∀ a : F, D a ∈ F) ∧
      ∀ a : F, w (D a) * LocalMonomialization.valDist w T C ≤ w (a : Ω)

def SeparableOfDerivationNeZero : Prop :=
  ∀ (C F : IntermediateField k Ω) (D : Derivation k F Ω) (S T : F), IsAlgClosed C → C ≤ F →
    (∀ a : F, (a : Ω) ∈ C → D a = 0) → D S ≠ 0 →
    IsIntegral (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω) →
    IsSeparable (C ⊔ k⟮(S : Ω)⟯ : IntermediateField k Ω) (T : Ω)

end Desingularization.LogResolution.Henselization
