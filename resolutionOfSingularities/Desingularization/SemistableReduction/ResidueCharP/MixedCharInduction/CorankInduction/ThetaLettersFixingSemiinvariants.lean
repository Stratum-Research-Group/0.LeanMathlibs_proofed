import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnEmbeddingPush
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation

open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding StartingFamilyData
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord

namespace ThetaLetters

open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts

variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra gr.Eb (OfResidueField κ)]

theorem exists_theta_letters_fixing_semiinvariants (hT : ExistsEquivariantMultiLetter.{u}) [IsAlgClosed kk] [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.MixedCharHahnFields.IsCompatibleHahnEmbedding gr κ)
    (K : IntermediateField gr.Eb (OfResidueField κ)) (hV : IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (OfResidueField κ)) K)) {N : ℕ} (a : Fin N → OfResidueField κ)
    (ha : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1) {n : ℕ} (FF : Fin n → ParameterFamily K a) (hG : ∀ t, (FF t).HasGroupLaw)
    (t₀ : Fin n) (j₀ : Fin N) (sd : EntireAdditiveLetterData (FF t₀) j₀) :
    ∃ (e : ℕ) (Θ Θi : EntireLetter gr.Eb (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e), Nonempty (ThetaPushProperties gr.Eb (OfResidueField κ) p K a FF Θ Θi) ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation (OfResidueField κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act P s f = P f ∧ Θi.act P s f = P f := by
  obtain ⟨e, Θ, Θi, he, hg, hgi, hinv, -, hcont, hadd, hnn, hcomm, hfix, D, hψ⟩ :=
    hT kk gr κ p hinf hH K hV N a ha n FF hG t₀ j₀ sd
  choose ψ hψ using hψ
  refine ⟨e, Θ, Θi, ⟨?_⟩, hfix⟩
  exact
    { e_pos := he
      gr := ⟨hg, hgi⟩
      inv := fun P s hP hs => hinv P s (fun f => hP f) hs
      cont := hcont
      add := hadd
      notNull := hnn
      comm := hcomm
      D := D
      ψ := ψ
      ψ_mem := fun t => (hψ t).1
      ψ_deg := fun t => (hψ t).2.1
      ψ_lead := fun t => ⟨(hψ t).2.2.1, (hψ t).2.2.2.1⟩
      ψ_near := fun t z hz hl Q₁ Q₂ h1 h2 =>
        (hψ t).2.2.2.2 z hz (fun l => by
          have h := hl l
          have hz' : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := Sum.elim_comp_inl_inr z
          first
            | (exact h)
            | (rw [← hz']; exact h)
            | (rw [← hz']; simpa [evalAdditiveSystem, apv, Function.comp_def] using h)
            | (simpa [evalAdditiveSystem, apv, Function.comp_def] using h)
            | (simpa [evalAdditiveSystem, apv, Function.comp_def, Sum.elim_comp_inl_inr] using h)
            | (convert h using 2 <;> simp [evalAdditiveSystem, apv, Function.comp_def] <;> done)
            | (convert h using 3 <;> simp [evalAdditiveSystem, apv, Function.comp_def] <;> done)) Q₁ Q₂ h1 h2 }

end ThetaLetters

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
