import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def LocalUniformizationType (l : IntermediateField k Ω) : Prop :=
  ∀ l' : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w l') → Algebra.trdeg k l' = Algebra.trdeg k l → LocalUniformizationAbove w l'

variable {k Ω} in
noncomputable def listPotential (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)) : ℕ :=
  potential w l U (∏ P ∈ ψ, P)

def SemistableModelExists : Prop :=
  ∀ (K l : IntermediateField k Ω) (T : Ω), IsValuedFunctionFieldOverGround k (restrict w K) → IsTerminal w K l T →
    LocalUniformizationType k Ω w l → LocalUniformizationAbove w K

def TowerLocalUniformization (n : ℕ) : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → Algebra.trdeg k K ≤ n → HasPositiveCorank w K →
    ∃ l T, IsTerminal w K l T

def AbhyankarInequality : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → ¬ HasPositiveCorank w K → LocalUniformizationAbove w K

def LocalUniformizationOfTowers : Prop :=
  ∀ n, TowerLocalUniformization k Ω w n → ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → Algebra.trdeg k K ≤ n → LocalUniformizationAbove w K

def IsPGroupExtension : Prop :=
  ∀ E L : IntermediateField k Ω, HasIsomorphicValueGroup w E → E ≤ L → (∀ a ∈ L, IsSeparable E a) → E ≠ L →
    (∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a) →
    (∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1) →
    ∃ y ∈ L, y ∉ E ∧ y ^ p - y ∈ E

def LocalUniformizationOfArtinSchreier : Prop :=
  ∀ (C F : IntermediateField k Ω) (T y : Ω), IsAlgClosed C → (F : Set Ω) = henselization w (C ⊔ k⟮T⟯) →
    0 < dist w T C → (∀ c ∈ C, w (T - c) ≠ dist w T C) → y ∉ F → y ^ p - y ∈ F →
    ∃ y' : Ω, henselization w (C ⊔ k⟮y'⟯) = henselization w (F ⊔ k⟮y⟯) ∧ 0 < dist w y' C ∧
      ∀ c ∈ C, w (y' - c) ≠ dist w y' C

def LocalUniformizationOfClosure : Prop :=
  ∀ (C : IntermediateField k Ω) (T T' : Ω), IsAlgClosed C → T' ∈ henselization w (C ⊔ k⟮T⟯) →
    w (T' - T) < dist w T C → henselization w (C ⊔ k⟮T'⟯) = henselization w (C ⊔ k⟮T⟯)

def ambient : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v →
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0)
      (F : IntermediateField k Ω), IsValuedFunctionFieldOverGround k (restrict w F) ∧ Algebra.trdeg k F = Algebra.trdeg k K ∧
      (Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (w.comap (algebraMap k Ω)) (restrict w F) → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (v.comap (algebraMap k K)) v)

def LocalUniformizationForAll (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v →
    Algebra.trdeg k K ≤ n → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (v.comap (algebraMap k K)) v

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
