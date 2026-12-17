import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamilyMapExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CompatibleFamilyMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem exists_extend_embedding_adjoin_fixing_params (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) :
    ∃ Qa' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a →ₐ[gr.Eb] OfResidueField κ,
      (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : OfResidueField κ) = f' → Qa' f' = Y.Q f) ∧
      (∀ i (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f' : OfResidueField κ) = a i → Qa' f' = a i) := by
  have hu : IsGaussTuple (normValuation _) (adjoinParams (adjoinParams K₀ T) a).val ![Y.u] ![Y.ru] := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ∘ Fin.castAdd (X.e + X.e) = ![Y.u] :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castAdd (X.e + X.e) = ![Y.ru] :=
      funext fun i => Fin.append_left _ _ i
    rw [e1, e2] at this
    exact this
  have hGK : IsGaussTuple (normValuation _) (adjoinParams (adjoinParams K₀ T) ![Y.u]).val a 1 := MonomialSumsInAdjoinParams.isGaussTuple_adjoinParams_swap H.ga hu
  have : CompleteSpace (OfResidueField κ) := (hLargeAndComplete kk gr κ p H.inf H.hahn).2
  have hg1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have hGQ : IsGaussTuple (normValuation _) Y.Q a 1 := by
    have h := isGaussTuple_of_forall_mem (φ := Y.Q) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
    have := isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hM2 : ∀ i, a i ∈ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a := fun i =>
    (le_sup_right : adjoin gr.Eb (range a) ≤ _) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  obtain ⟨ψ, hψL, hψb, -⟩ := exists_algHom_extend_of_isGaussTuple le_sup_left hM2 le_rfl (fun _ => zero_lt_one) hGK hGQ
  refine ⟨ψ, fun f f' hff' => ?_, fun i f' hf' => ?_⟩
  · have e : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext (by
      rw [IntermediateField.coe_inclusion]; exact hff'.symm)
    rw [e, hψL]
  · have e : f' = ⟨a i, hM2 i⟩ := Subtype.ext hf'
    rw [e, hψb]

theorem isTorusAction_of_isCompatibleFamilyMap (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) (t : Fin n) (i : Fin j)
    (htor : (FF t).IsTorusAction K₀ T i) (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) (hC : IsCompatibleFamilyMap Y t Φ₁) :
    Φ₁.IsTorusAction (GaussVariableAdjoin.imageBaseField Y) (GaussVariableAdjoin.imageVars Y) i ∧ Φ₁.g Y.u = Y.u := by
  obtain ⟨Qa', h1, h2⟩ := exists_extend_embedding_adjoin_fixing_params hLargeAndComplete Y H
  obtain ⟨l, hK0, hT⟩ := htor
  have hind := hC.2.2 Qa' h1 h2
  have hmemKu : ∀ z ∈ adjoinParams K₀ T, z ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] := fun z hz => (le_sup_left : adjoinParams K₀ T ≤ _) hz
  have hmemKua : ∀ z ∈ adjoinParams (adjoinParams K₀ T) ![Y.u], z ∈ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a := fun z hz =>
    (le_sup_left : adjoinParams (adjoinParams K₀ T) ![Y.u] ≤ _) hz
  have hTK : ∀ i', T i' ∈ adjoinParams K₀ T := fun i' =>
    (le_sup_right : adjoin gr.Eb (range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨i', rfl⟩)
  refine ⟨⟨Fin.castAdd X.e l, fun f hf => ?_, fun i' => ?_⟩, hC.1⟩
  · obtain ⟨x, rfl⟩ := hf
    have hx : ((x : K₀) : OfResidueField κ) ∈ adjoinParams K₀ T := (le_sup_left : K₀ ≤ adjoinParams K₀ T) x.2
    have e1 := hind ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ hx (by simp [hK0 x x.2])
    rw [h1 ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ rfl] at e1
    exact e1
  · have hT' := hT i'
    have hTu : T i' ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] := hmemKu _ (hTK i')
    have ha : ∀ m, a m ∈ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a := fun m =>
      (le_sup_right : adjoin gr.Eb (range a) ≤ _) (subset_adjoin gr.Eb _ ⟨m, rfl⟩)
    split_ifs with hi
    · have hh : T i' * (1 + a l) ∈ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a :=
        mul_mem (hmemKua _ hTu) (add_mem (one_mem _) (ha l))
      have e1 := hind ⟨T i', hTu⟩ ⟨_, hh⟩ (hTK i') (by rw [if_pos hi] at hT'; exact hT')
      have e2 : (⟨T i' * (1 + a l), hh⟩ : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a) =
          ⟨T i', hmemKua _ hTu⟩ * (1 + ⟨a l, ha l⟩) := Subtype.ext (by simp)
      rw [e2, map_mul, map_add, map_one, h1 ⟨T i', hTu⟩ _ rfl, h2 l _ rfl] at e1
      show Φ₁.g (Y.Q ⟨T i', _⟩) = Y.Q ⟨T i', _⟩ * (1 + Fin.append a Y.c (Fin.castAdd X.e l))
      rw [Fin.append_left]
      exact e1
    · have e1 := hind ⟨T i', hTu⟩ ⟨T i', hmemKua _ hTu⟩ (hTK i') (by rw [if_neg hi] at hT'; exact hT')
      rw [h1 ⟨T i', hTu⟩ _ rfl] at e1
      exact e1

end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily
