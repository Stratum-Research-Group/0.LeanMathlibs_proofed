import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def IsFunctionField {kk : Type u} [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] : Prop :=
  ∃ s : Finset K, IntermediateField.adjoin g.Eb (s : Set K) = ⊤

def IsSemistableAt {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] (ϖ : Ks) (S : Subalgebra kk Ks) : Prop :=
  ∃ C : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ}), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    Desingularization.LogRegularModels.IsUnitIn S (ϖ * (∏ i, (C.e i : Ks))⁻¹)

def FieldExtensionProperty (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop := ∀ n, Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim kk n

def ExistsLogCoordinateBlowup {kk : Type u} [Field kk] (g : ValuedGround kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    (∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (uniformizerIdeal g K) R) →
    ∃ I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X I (uniformizerIdeal g K) ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (uniformizerIdeal g K) R

def ExistsSemistableRefinement {kk : Type u} [Field kk] (g : ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (uniformizerIdeal g (K i)) R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₀ : DiscretelyValuedSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, L₁ i ≤ L i) ∧
      (∀ i, (L i).toDiscretelyValuedSubfield = L₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (uniformizerIdeal g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (uniformizerIdeal g (K i)) (𝔨 i) R) ∧
      (∀ i, ∀ R ∈ V i, 𝔨 i R = (L i).spanImage R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R)}) ∧
      (∀ i, SpaceIsOfLevel (L i) (V i) ∧ IdealIsOfLevelOn (L i) (V i) (𝔨 i) ∧ SpaceIsOfLevel (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), IsVertical g R → IsPointDefinedOver (L i) R ∧ IsSemistableAt (L i).formUniformizer ((L i).comapSubalgebra R)

def IsGroundOf {k : Type u} [Field k] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
    (g : ValuedGround k) (ι : O →ₐ[k] g.Eb) : Prop :=
  Function.Injective ι ∧
      (∀ x : g.Eb, x ∈ g.E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) ∧
      (∀ a : O, g.vE (ι a) ≤ 1 ∧ (g.vE (ι a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)) ∧
      (∀ x ∈ g.E₀, g.vE x ≤ 1 → ∃ a : O, ι a = x) ∧
      ∃ ϖ : O, Irreducible ϖ ∧ ι ϖ = g.π

end Desingularization.SemistableReduction.LevelSubrings
