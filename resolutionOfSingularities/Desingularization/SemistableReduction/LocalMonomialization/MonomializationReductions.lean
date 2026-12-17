import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def LocalMonomializationSameTrdeg (l : IntermediateField k Ω) : Prop :=
  ∀ l' : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l') → Algebra.trdeg k l' = Algebra.trdeg k l → HasLocalMonomialization w l'

def MonomializationOfTerminal : Prop :=
  ∀ (K l : IntermediateField k Ω) (T : Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → Desingularization.IsTerminalPresentation w K l T →
    LocalMonomializationSameTrdeg k Ω w l → HasLocalMonomialization w K

def TerminalPointsExist (n : ℕ) : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → Algebra.trdeg k K ≤ n → HasPosCorank w K →
    ∃ l T, Desingularization.IsTerminalPresentation w K l T

def AbhyankarLocalMonomialization : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → ¬ HasPosCorank w K → HasLocalMonomialization w K

def LocalMonomializationOfTerminalPoints : Prop :=
  ∀ n, TerminalPointsExist k Ω w n → ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → Algebra.trdeg k K ≤ n → HasLocalMonomialization w K

def ArtinSchreierSubextensionExists : Prop :=
  ∀ E L : IntermediateField k Ω, IsConjugateIsometric w E → E ≤ L → (∀ a ∈ L, IsSeparable E a) → E ≠ L →
    (∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a) →
    (∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1) →
    ∃ y ∈ L, y ∉ E ∧ y ^ p - y ∈ E

def ArtinSchreierTypeFourPoint : Prop :=
  ∀ (C F : IntermediateField k Ω) (T y : Ω), IsAlgClosed C → (F : Set Ω) = Desingularization.henselization w (C ⊔ k⟮T⟯) →
    0 < infDist w T C → (∀ c ∈ C, w (T - c) ≠ infDist w T C) → y ∉ F → y ^ p - y ∈ F →
    ∃ y' : Ω, Desingularization.henselization w (C ⊔ k⟮y'⟯) = Desingularization.henselization w (F ⊔ k⟮y⟯) ∧ 0 < infDist w y' C ∧
      ∀ c ∈ C, w (y' - c) ≠ infDist w y' C

def HenselizationStableUnderApprox : Prop :=
  ∀ (C : IntermediateField k Ω) (T T' : Ω), IsAlgClosed C → T' ∈ Desingularization.henselization w (C ⊔ k⟮T⟯) →
    w (T' - T) < infDist w T C → Desingularization.henselization w (C ⊔ k⟮T'⟯) = Desingularization.henselization w (C ⊔ k⟮T⟯)

def AlgClosedEmbeddingTransfer : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v →
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (F : IntermediateField k Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w F) ∧ Algebra.trdeg k F = Algebra.trdeg k K ∧
      (Desingularization.MonomialChartUniformization k (Desingularization.restrict w F) → Desingularization.MonomialChartUniformization k v)

end Desingularization.SemistableReduction.LocalMonomialization
