import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SeriesCoeffSubring
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem etaleSeriesHaveCoeffsInFieldOfDefinition_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EtaleSeriesHaveCoeffsInFieldOfDefinition g.vE := by
  intro K _ _ σ _ A B s hAc hB hX hC hs b hb
  classical
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hAc.1 hAc.2.1)
  let τ : K →ₐ[g.Eb] MvPowerSeries σ K := (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars g.Eb
  have hτ : ∀ f, τ f = C f := fun f => by
    show algebraMap K (MvPowerSeries σ K) f = C f
    rw [MvPowerSeries.algebraMap_apply]; rfl
  have hM : Desingularization.SemistableReduction.LevelSubrings.MoveIsOfLevel L₀ (⇑τ) := fun y d => by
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
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.eventually_exists_etale_model τ A B s L₀ hM hK hB hX (fun a => by rw [hC, hτ]) hs {⟨b, hb⟩}
  obtain ⟨B', _, t', φ, -, -, -, hF, -, -, hφ⟩ := hmod L₁ le_rfl
  obtain ⟨z, hz⟩ := hF ⟨b, hb⟩ (Finset.mem_singleton_self _)
  refine (Desingularization.SemistableReduction.LevelSubrings.hasCoeffsInFieldOfDefinition_iff_exists_seriesIsOfLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence g b).mpr ⟨L₁, fun d => ?_⟩
  have h1 := hφ z d
  rw [hz] at h1
  exact RingHom.mem_fieldRange.mp ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L₁ A _).mp h1).2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
