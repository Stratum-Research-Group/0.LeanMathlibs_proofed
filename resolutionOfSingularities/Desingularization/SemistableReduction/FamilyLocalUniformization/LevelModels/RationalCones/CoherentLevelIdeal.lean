import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def IdealLevelOnOfLevelForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 → Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍 → Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J

section
variable {kk : Type u} [Field kk]

def ExistsCoherentLevelIdealAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, ∀ s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i), ∃ 𝔍 : Desingularization.LogRegularModels.IdealSheaf kk (L i).formField, Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 ∧ Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 (L i).uniformizerIdeal ∧
        ∀ R ∈ V i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = (L i).spanImage R (𝔍 ((L i).comapSubalgebra R))
end

def ExistsCoherentLevelIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentLevelIdealAt g

theorem monomialIdealCoherent_of_existsCoherentLevelIdeal (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hUp : Desingularization.SemistableReduction.LevelSubrings.ExistsIdealWithLevelForm.{u}) (hLO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealLevelOnOfLevelForm.{u}) (hAC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentLevelIdeal.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealCoherent.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i
  obtain ⟨s⟩ := hSp kk g (K i) (L i) (V i) (hV i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (hRam.1 i) (hS.2.1 i).1)
  obtain ⟨𝔍, h1, h2, h3⟩ := hAC p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  obtain ⟨J, hJ1, -, hJ3, hJ4⟩ := hUp kk g (K i) (L i) (V i) s 𝔍 (hV i) h1 h2
  have heq : ∀ R ∈ V i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = J R := fun R hR => by
    rw [hJ4 R hR, h3 R hR]
  refine ⟨fun A hA hAV => ?_, fun A hA hAL hAV => ?_⟩
  · obtain ⟨S, hS1, hS2, hS3, hgen⟩ := hJ1 A hA hAV
    exact ⟨S, hS1, hS2, hS3, fun R hR => by rw [heq R (hAV hR)]; exact hgen R hR⟩
  · obtain ⟨S, hS1, hS2, hgen⟩ := hLO kk g (K i) (L i) (V i) s J 𝔍 (hV i) hJ1 h1 hJ3 A hA hAL hAV
    exact ⟨S, hS1, hS2, fun R hR => by rw [heq R (hAV hR)]; exact hgen R hR⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
