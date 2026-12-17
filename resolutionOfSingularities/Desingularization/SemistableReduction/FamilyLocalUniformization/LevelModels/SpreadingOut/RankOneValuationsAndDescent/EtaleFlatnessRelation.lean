import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleFlatLift
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SeriesCoeffSubring
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem etaleFlatnessRelationOfFiniteLevel_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel g.vE := by
  intro K _ _ σ _ τ A B t hτ hM hA hK hB hX hC ht b hb c hc x hb0 hx hxl hbx
  classical
  obtain ⟨La, hLa⟩ := (Desingularization.SemistableReduction.LevelSubrings.mapsFieldOfDefinitionToPowerSeries_iff_exists_moveIsOfLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence g (⇑τ)).mp hM
  obtain ⟨Lb, hLb⟩ := (Desingularization.SemistableReduction.LevelSubrings.hasCoeffsInFieldOfDefinition_iff_exists_seriesIsOfLevel Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence g x).mp hxl
  obtain ⟨L₁, Y, h01, -, -, hmod⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.eventually_exists_etale_model τ A B t La hLa hK hB hX hC ht {⟨b, hb⟩, ⟨c, hc⟩}
  obtain ⟨L₂, h12, hb2⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 L₁ Lb
  obtain ⟨L, h2L, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₂ A hA.1 0
  obtain ⟨B', _, t', φ, ht', hX', hC', hF, -, hτio, hφ⟩ := hmod L (h12.trans h2L)
  have hN : IsNoetherianRing (L.comapSubalgebra A) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hA.1 hch
  let φK : B' →+* MvPowerSeries σ K := B.val.toRingHom.comp φ
  obtain ⟨j, hj, hjφ⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_flat_lift_of_etale τ hτ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl_injective L A) hτio t' ht' φK hX' hC' hφ
  obtain ⟨b', hb'⟩ := hF ⟨b, hb⟩ (by simp)
  obtain ⟨c', hc'⟩ := hF ⟨c, hc⟩ (by simp)
  have hb'' : φK b' = b := congrArg (fun z : B => (z : MvPowerSeries σ K)) hb'
  have hc'' : φK c' = c := congrArg (fun z : B => (z : MvPowerSeries σ K)) hc'
  have hxL : ∀ d, coeff d x ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) := fun d =>
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L A _).mpr
      ⟨hx d, (hb2.trans h2L).2 (RingHom.mem_fieldRange.mpr (hLb d))⟩
  obtain ⟨n, a, y, hy, h1, hxa⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_sum_eq_one_mul_mem_range_of_mul_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl L A) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.levelSubalgebraIncl_injective L A) φK j hj hjφ b' c' x hxL
      (by rw [hb'']; exact hb0) (by rw [hb'', hc'']; exact hbx)
  refine ⟨n, fun l => φ (a l), y, fun l d => ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.mem_range_levelSubalgebraIncl_iff L A _).mp (hy l d)).1, h1,
    fun l => ?_⟩
  obtain ⟨w, hw⟩ := hxa l
  show x * φK (a l) ∈ B
  rw [← hw]
  exact (φ w).2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
