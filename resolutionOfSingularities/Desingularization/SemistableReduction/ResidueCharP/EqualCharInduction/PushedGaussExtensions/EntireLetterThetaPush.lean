import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnEmbeddingPush
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
namespace EntireLetterTheta
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_entireLetter_thetaPushProperties (hT : ExistsEquivariantTranslationAction.{u}) [IsAlgClosed kk] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.EqualCharHahnFields.IsCompatibleHahnEmbedding gr κ)
    (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hV : IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K)) {N : ℕ} (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
    (ha : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K.val a 1) {n : ℕ} (FF : Fin n → ParameterFamily K a) (hG : ∀ t, (FF t).HasGroupLaw)
    (t₀ : Fin n) (j₀ : Fin N) (sd : StartingFamilyData (FF t₀) j₀) :
    ∃ (e : ℕ) (Θ Θi : EntireLetter gr.Eb (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (AbsorbingWords.RealHahnSeriesField κ) e), Nonempty (ThetaPushProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ) p K a FF Θ Θi) ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → (∀ i, ‖s i‖ ≤ 1) →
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
          first
            | (rw [← additiveSystemValue_eq_evalCharacter]; exact hl l)
            | exact hl l
            | simpa [_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.additiveSystemValue_eq_evalCharacter] using hl l) Q₁ Q₂ h1 h2 }

end EntireLetterTheta
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
