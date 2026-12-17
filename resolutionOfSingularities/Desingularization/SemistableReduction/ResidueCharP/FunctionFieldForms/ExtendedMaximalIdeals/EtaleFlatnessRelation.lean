import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FlatLiftOfEtale
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleModelLevels
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etaleFlatnessRelationOfFiniteLevel_of_rankOneBase {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel g.vE := by
  intro K _ _ σ _ τ A B t hτ hM hA hK hB hX hC ht b hb c hc x hb0 hx hxl hbx
  classical
  obtain ⟨La, hLa⟩ := (mapsFieldOfDefinitionToPowerSeries_iff_exists_isMoveOverForm fieldFormRange_iff_isLevel g (⇑τ)).mp hM
  obtain ⟨Lb, hLb⟩ := (hasCoeffsInFieldOfDefinition_iff_exists_isSeriesOverForm fieldFormRange_iff_isLevel g x).mp hxl
  obtain ⟨L₁, Y, h01, -, -, hmod⟩ :=
    EtaleDescent.eventually_exists_etale_model τ A B t La hLa hK hB hX hC ht {⟨b, hb⟩, ⟨c, hc⟩}
  obtain ⟨L₂, h12, hb2⟩ := (fieldFormsDirected kk g K).1 L₁ Lb
  obtain ⟨L, h2L, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₂ A hA.1 0
  obtain ⟨B', _, t', φ, ht', hX', hC', hF, -, hτio, hφ⟩ := hmod L (h12.trans h2L)
  have hN : IsNoetherianRing (L.restrictSubalgebra A) := isNoetherianRing_restrictSubalgebra L A hA.1 hch
  let φK : B' →+* MvPowerSeries σ K := B.val.toRingHom.comp φ
  obtain ⟨j, hj, hjφ⟩ :=
    EtaleDescent.exists_flat_lift_of_etale τ hτ (EtaleDescent.levelInclusion L A) (EtaleDescent.levelInclusion_injective L A) hτio t' ht' φK hX' hC' hφ
  obtain ⟨b', hb'⟩ := hF ⟨b, hb⟩ (by simp)
  obtain ⟨c', hc'⟩ := hF ⟨c, hc⟩ (by simp)
  have hb'' : φK b' = b := congrArg (fun z : B => (z : MvPowerSeries σ K)) hb'
  have hc'' : φK c' = c := congrArg (fun z : B => (z : MvPowerSeries σ K)) hc'
  have hxL : ∀ d, coeff d x ∈ Set.range (EtaleDescent.levelInclusion L A) := fun d =>
    (EtaleDescent.mem_range_levelInclusion_iff L A _).mpr
      ⟨hx d, (hb2.trans h2L).2 (RingHom.mem_fieldRange.mpr (hLb d))⟩
  obtain ⟨n, a, y, hy, h1, hxa⟩ :=
    EtaleDescent.exists_sum_eq_one_mul_mem_range_of_flat (EtaleDescent.levelInclusion L A) (EtaleDescent.levelInclusion_injective L A) φK j hj hjφ b' c' x hxL
      (by rw [hb'']; exact hb0) (by rw [hb'', hc'']; exact hbx)
  refine ⟨n, fun l => φ (a l), y, fun l d => ((EtaleDescent.mem_range_levelInclusion_iff L A _).mp (hy l d)).1,
    h1, fun l => ?_⟩
  obtain ⟨w, hw⟩ := hxa l
  show x * φK (a l) ∈ B
  rw [← hw]
  exact (φ w).2

end Desingularization.SemistableReduction.LevelIdeals
