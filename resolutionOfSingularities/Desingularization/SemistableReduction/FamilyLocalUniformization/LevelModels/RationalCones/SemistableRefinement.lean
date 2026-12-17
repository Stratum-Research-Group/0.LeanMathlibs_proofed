import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk]

def ExistsStrataComplexOfVerticalAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) → (∃ i, ∃ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) → ∀ L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i),
    ∃ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)),
      (∀ i, L₁ i ≤ L₂ i) ∧ (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev

def SemistableRefineNoVerticalAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) → (∀ i, ∀ R ∈ V i, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) → ∀ L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i),
    ∃ (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, L₁ i ≤ L i) ∧
      (∀ i, (L i).toDiscretelyValuedSubfield = L₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) (𝔨 i) R) ∧
      (∀ i, ∀ R ∈ V i, 𝔨 i R = (L i).spanImage R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R)}) ∧
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (V i) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver (L i) R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (L i).formUniformizer ((L i).comapSubalgebra R)
end

def ExistsStrataComplexOfVertical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrataComplexOfVerticalAt g

def SemistableRefineNoVertical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableRefineNoVerticalAt g

theorem existsSemistableRefinement_of_strataComplex (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrataComplexOfVertical.{u}) (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableRefineNoVertical.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsRamifiedLevel.{u}) (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentMonomialIdeal.{u}) (h5 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupSemistable.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSemistableRefinementOfToroidalReduction.{u} := by
  intro hK p _ kk _ _ _ g hR h K _ _ V hF hV hG L₁
  by_cases hv : ∃ i, ∃ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · obtain ⟨L₂₀, L₂, n, r, Vc, ℓ, le, gm, cellAt, idx, ev, hL12, hL2, hS⟩ := h1 p kk g h K V hF hV hG hv L₁
    obtain ⟨c, T, ω, hO⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isUnimodularConcaveTriangulation hK n r Vc ℓ le gm hS.1
    obtain ⟨L₀, L, hRam⟩ := h3 p kk g h K L₂₀ L₂ c hL2 hO.1
    obtain ⟨k, 𝔨, hk, hI, hJ⟩ :=
      h4 p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
    have hC := h5 p kk g hR h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI
      (fun i => ⟨(hJ i).1, (hJ i).2.1⟩)
    exact ⟨L₀, L, 𝔨, fun i => le_trans (hL12 i) (hRam.1 i), hRam.2.1, fun i => ⟨(hJ i).1, (hJ i).2.1, (hC i).1⟩,
      fun i => (hJ i).2.2.1, fun i => (hJ i).2.2.2.1, fun i => ⟨(hJ i).2.2.2.2.1, (hJ i).2.2.2.2.2, (hC i).2.1⟩,
      fun i => (hC i).2.2⟩
  · exact h0 p kk g hR h K V hF hV hG (fun i R hRV hRv => hv ⟨i, R, hRV, hRv⟩) L₁

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
