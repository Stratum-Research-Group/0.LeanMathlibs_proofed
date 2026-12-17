import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleModelLevels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MoveOfLevelMaps
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etaleSeriesHaveCoeffsInFieldOfDefinition_of_rankOneBase {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EtaleSeriesHaveCoeffsInFieldOfDefinition g.vE := by
  intro K _ _ σ _ A B s hAc hB hX hC hs b hb
  classical
  obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hAc.1 hAc.2.1)
  let τ : K →ₐ[g.Eb] MvPowerSeries σ K :=
    (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars g.Eb
  have hτ : ∀ f, τ f = C f := fun f => by
    show algebraMap K (MvPowerSeries σ K) f = C f
    rw [MvPowerSeries.algebraMap_apply]; rfl
  have hM : IsMoveOverForm L₀ (⇑τ) := fun y d => by
    rw [hτ, coeff_C]
    split_ifs
    · exact ⟨y, rfl⟩
    · exact ⟨0, map_zero _⟩
  have hK : ∀ f ∈ (A : Set K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) (τ f) := fun f hf d => by
    rw [hτ, coeff_C]
    split_ifs
    · exact hf
    · exact A.zero_mem
  obtain ⟨L₁, Y, -, -, -, hmod⟩ :=
    EtaleDescent.eventually_exists_etale_model τ A B s L₀ hM hK hB hX (fun a => by rw [hC, hτ]) hs {⟨b, hb⟩}
  obtain ⟨B', _, t', φ, -, -, -, hF, -, -, hφ⟩ := hmod L₁ le_rfl
  obtain ⟨z, hz⟩ := hF ⟨b, hb⟩ (Finset.mem_singleton_self _)
  refine (hasCoeffsInFieldOfDefinition_iff_exists_isSeriesOverForm fieldFormRange_iff_isLevel g b).mpr ⟨L₁, fun d => ?_⟩
  have h1 := hφ z d
  rw [hz] at h1
  exact RingHom.mem_fieldRange.mp ((EtaleDescent.mem_range_levelInclusion_iff L₁ A _).mp h1).2

end Desingularization.SemistableReduction.LevelIdeals
