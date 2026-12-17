import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamiliesOverValuedGround
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace EventuallyOnCharts

theorem additiveSystemValue_eq_evalCharacter {κ : Type u} [NormedField κ] (p : ℕ) {e : ℕ} (χ : Fin e ⊕ Fin e → Polynomial κ)
    (z : Fin e ⊕ Fin e → κ) : additiveSystemValue p χ id (z ∘ Sum.inl) (z ∘ Sum.inr) = evalCharacter p χ z := by
  simp only [additiveSystemValue, evalCharacter, evalAdditive, Sum.elim_comp_inl_inr, id]

variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_thetaPushProperties_of_isHahnEmbedding (hT : ExistsThetaLetterOverValuedGround.{u}) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.LevelSubrings.IsHahnEmbedding gr κ)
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
        (hψ t).2.2.2.2 z hz (fun l => by rw [← additiveSystemValue_eq_evalCharacter]; exact hl l) Q₁ Q₂ h1 h2 }

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
