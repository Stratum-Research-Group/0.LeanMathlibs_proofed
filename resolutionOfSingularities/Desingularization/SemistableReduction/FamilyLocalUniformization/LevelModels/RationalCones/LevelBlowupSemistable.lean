import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.MonomialWeightIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def SpreadOutExistsAtLevel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L X → Nonempty (Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X)

def IdealLevelFormExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) → Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J →
    ∃ 𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField, Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 ∧ Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍

def NormalizedBlowupIsVariety : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)

def SemistableUniformizerRadical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (Ks : Type u) [Field Ks] [Algebra kk Ks]
    (ϖ : Ks) (S : Subalgebra kk Ks), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ S → ∀ (y : Ks) (m : ℕ), y ∈ S → y ^ m ∈ Desingularization.LogRegularModels.spanIn S {ϖ} → 0 < m →
      y ∈ Desingularization.LogRegularModels.spanIn S {ϖ}

section
variable {kk : Type u} [Field kk]

def LevelBlowupSemistableAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (k : ℕ) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      (∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) →
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i))) →
      ∀ i, Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (V i) (𝔨 i) ∧ ∀ (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i)) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk (L i).formField), Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 →
        Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s (𝔨 i) 𝔍 → ∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, (L i).formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S' → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S' ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (L i).formUniformizer S'
end

def LevelBlowupSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelBlowupSemistableAt g

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
