import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isFractionSubalgebra_of_mem_isSeparatedVariety {K : Type u} [Field K] [Algebra k K] (hV : CommutativeAlgebra.VarietyProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk)
    {W : ModelSpace vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hR : R ∈ W) : IsFractionSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hloc := (hB.spec_iff.1 hRA).2
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  exact ⟨a, hloc.1 ha, b, hloc.1 hb, hb0, rfl⟩

section
variable {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}

theorem isPurelyTranscendentalBy_of_isCube {N : ι → ℕ} (h : IsCube A₀ Ac ic μ N) : IsPurelyTranscendentalBy ic μ := ⟨h.indep, h.gen⟩

theorem existsUnique_isGaussExtension_of_isCube (hG : GaussExtensionProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N)
    (hη : η ∈ A₀.F.tube A₀.variety) :
    ∃ ζ : (ι → ℝ) → Ac.Point, ∀ c : ι → ℝ, (∀ a, 0 < c a) → IsGaussExtension ic μ c η (ζ c) ∧
      ∀ ζ', IsGaussExtension ic μ c η ζ' → ζ' = ζ c := by
  have hfr : IsFractionSubalgebra η.R := isFractionSubalgebra_of_mem_isSeparatedVariety hV hB A₀.F.var hη.1
  have ex := fun (c : ι → ℝ) (h : ∀ a, 0 < c a) => hG.ex ic μ c η (isPurelyTranscendentalBy_of_isCube hc) hfr h
  classical
  refine ⟨fun c => if h : ∀ a, 0 < c a then (ex c h).exists.choose
    else (ex (fun _ => 1) (fun _ => one_pos)).exists.choose, fun c hc => ?_⟩
  simp only [dif_pos hc]
  exact ⟨(ex c hc).exists.choose_spec, fun ζ' h' => (ex c hc).unique h' (ex c hc).exists.choose_spec⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
