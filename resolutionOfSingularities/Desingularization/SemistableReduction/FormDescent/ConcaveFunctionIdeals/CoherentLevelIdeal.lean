import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

section

variable {kk : Type u} [Field kk]

def ExistsCoherentLevelIdealAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) →
    ∀ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, ∀ s : FormModel (L i) (V i), ∃ 𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf (L i).valuation (L i).FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 (L i).uniformizerIdeal ∧
        ∀ R ∈ V i, concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = (L i).extendIdeal R (𝔍 ((L i).restrictSubalgebra R))

end

def ExistsCoherentLevelIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), ExistsCoherentLevelIdealAt g

theorem concaveFunctionIdealCoherent_of_existsCoherentLevelIdeal (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hUp : ExistsIdealOfIdealForm.{u}) (hLO : IdealHasFormOnChartsOfIdealForm.{u}) (hAC : ExistsCoherentLevelIdeal.{u}) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ConcaveFunctionIdealCoherent.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i
  obtain ⟨s⟩ := hSp kk g (K i) (L i) (V i) (hV i) (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1)
  obtain ⟨𝔍, h1, h2, h3⟩ :=
    hAC p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  obtain ⟨J, hJ1, -, hJ3, hJ4⟩ := hUp kk g (K i) (L i) (V i) s 𝔍 (hV i) h1 h2
  have heq : ∀ R ∈ V i, concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = J R := fun R hR => by
    rw [hJ4 R hR, h3 R hR]
  refine ⟨fun A hA hAV => ?_, fun A hA hAL hAV => ?_⟩
  · obtain ⟨S, hS1, hS2, hS3, hgen⟩ := hJ1 A hA hAV
    exact ⟨S, hS1, hS2, hS3, fun R hR => by rw [heq R (hAV hR)]; exact hgen R hR⟩
  · obtain ⟨S, hS1, hS2, hgen⟩ := hLO kk g (K i) (L i) (V i) s J 𝔍 (hV i) hJ1 h1 hJ3 A hA hAL hAV
    exact ⟨S, hS1, hS2, fun R hR => by rw [heq R (hAV hR)]; exact hgen R hR⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
