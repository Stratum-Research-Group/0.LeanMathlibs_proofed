import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamilyMapExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {kk : Type u} [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem exists_extension_adjoinParams_embedding (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (H : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Qa' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a →ₐ[gr.Eb] Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ,
      (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a), (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) = f' → Qa' f' = Y.Q f) ∧
      (∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a), (f' : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) = a i → Qa' f' = a i) := by
  have hu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ∘ Fin.castAdd (X.e + X.e) = ![Y.u] :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castAdd (X.e + X.e) = ![Y.ru] :=
      funext fun i => Fin.append_left _ _ i
    rw [e1, e2] at this
    exact this
  have hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]).val a 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialSumsInAdjoinParams.isGaussTuple_adjoinParams_swap H.ga hu
  have : CompleteSpace (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := (hHahnFieldIsLargeAndComplete kk gr κ p H.inf H.hahn).2
  have hg1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_fieldRange_embedding Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Y H.ga
  have hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) Y.Q a 1 := by
    have h := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_forall_mem (φ := Y.Q) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hM2 : ∀ i, a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a := fun i =>
    (le_sup_right : adjoin gr.Eb (range a) ≤ _) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  obtain ⟨ψ, hψL, hψb, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_algHom_extend_of_isGaussTuple le_sup_left hM2 le_rfl (fun _ => zero_lt_one) hGK hGQ
  refine ⟨ψ, fun f f' hff' => ?_, fun i f' hf' => ?_⟩
  · have e : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext (by
      rw [IntermediateField.coe_inclusion]; exact hff'.symm)
    rw [e, hψL]
  · have e : f' = ⟨a i, hM2 i⟩ := Subtype.ext hf'
    rw [e, hψb]

theorem isTorusAction_of_isCompatibleFamilyMap (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u}) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (H : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) (t : Fin n) (i : Fin j)
    (htor : (FF t).IsTorusAction K₀ T i) (Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁) :
    Φ₁.IsTorusAction (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.baseFieldImage Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y) i ∧ Φ₁.g Y.u = Y.u := by
  obtain ⟨Qa', h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_extension_adjoinParams_embedding hHahnFieldIsLargeAndComplete Y H
  obtain ⟨l, hK0, hT⟩ := htor
  have hind := hC.2.2 Qa' h1 h2
  have hmemKu : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := fun z hz => (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ _) hz
  have hmemKua : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u], z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a := fun z hz =>
    (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] ≤ _) hz
  have hTK : ∀ i', T i' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T := fun i' => (le_sup_right : adjoin gr.Eb (range T) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨i', rfl⟩)
  refine ⟨⟨Fin.castAdd X.e l, fun f hf => ?_, fun i' => ?_⟩, hC.1⟩
  · obtain ⟨x, rfl⟩ := hf
    have hx : ((x : K₀) : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T := (le_sup_left : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) x.2
    have e1 := hind ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ hx (by simp [hK0 x x.2])
    rw [h1 ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ rfl] at e1
    exact e1
  · have hT' := hT i'
    have hTu : T i' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := hmemKu _ (hTK i')
    have ha : ∀ m, a m ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a := fun m =>
      (le_sup_right : adjoin gr.Eb (range a) ≤ _) (subset_adjoin gr.Eb _ ⟨m, rfl⟩)
    split_ifs with hi
    · have hh : T i' * (1 + a l) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a :=
        mul_mem (hmemKua _ hTu) (add_mem (one_mem _) (ha l))
      have e1 := hind ⟨T i', hTu⟩ ⟨_, hh⟩ (hTK i') (by rw [if_pos hi] at hT'; exact hT')
      have e2 : (⟨T i' * (1 + a l), hh⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) a) =
          ⟨T i', hmemKua _ hTu⟩ * (1 + ⟨a l, ha l⟩) := Subtype.ext (by simp)
      rw [e2, map_mul, map_add, map_one, h1 ⟨T i', hTu⟩ _ rfl, h2 l _ rfl] at e1
      show Φ₁.g (Y.Q ⟨T i', _⟩) = Y.Q ⟨T i', _⟩ * (1 + Fin.append a Y.c (Fin.castAdd X.e l))
      rw [Fin.append_left]; exact e1
    · have e1 := hind ⟨T i', hTu⟩ ⟨T i', hmemKua _ hTu⟩ (hTK i') (by rw [if_neg hi] at hT'; exact hT')
      rw [h1 ⟨T i', hTu⟩ _ rfl] at e1
      exact e1

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
