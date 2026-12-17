import Desingularization.WeakFactorization.CobordismEnds.ZeroWeightCharts
import Desingularization.WeakFactorization.CobordismEnds.MaximalWeightQuotients
import Desingularization.WeakFactorization.CobordismEnds.PrincipalOnLowerEnd
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k : Type u} [Field k]

theorem endsOfCobordism_of_weightedPowerPrincipalOnBlowup [Desingularization.PerfectBaseField k] (hHJ : WeightedPowerPrincipalOnBlowup k) {K L : Type u} [Field K] [Algebra k K] [Field L]
    [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)
    (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D)
    (hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D) : EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D := by
  intro hH
  have hpos : (0 : ℚ) < 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℚ) < (a₀ : ℚ) + b₀ + 1 := by
    have := Nat.cast_nonneg (α := ℚ) a₀; have := Nat.cast_nonneg (α := ℚ) b₀; linarith
  obtain ⟨d₁, hd₁, hslice⟩ := hC hH (1 / 2) hpos hlt
  refine ⟨2 * (a₀ + b₀ + 1).factorial * d₁, by positivity, fun d e hdiv hd => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro he
    obtain ⟨charts, -, hch, hq, hw⟩ := hslice d e (dvd_trans (dvd_mul_left _ _) hdiv) hd (by rw [he])
    have hlow := idealPrincipalOnLowerEnd_of_zeroWeightLiesOverIdealChart k
      (Desingularization.WeakFactorization.CobordismEnds.zeroWeightLiesOverIdealChart (k := k))
      F Y I a₀ b₀ J0 Jinf D hH hE hD d e hd he charts hch hq hw
    have hup := hHJ F Y I a₀ b₀ J0 Jinf D hH hE hD d e (dvd_trans (dvd_mul_right _ _) hdiv) hd he
    have hcohE : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y
        (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) a) := fun a =>
      Desingularization.WeakFactorization.BirationalCobordism.Saturation.isCoherentIdeal_inter
        Desingularization.WeakFactorization.CobordismEnds.subalgebraSpectrum_properties
        Desingularization.WeakFactorization.CobordismEnds.variety_properties
        Desingularization.WeakFactorization.CobordismEnds.idealSheaf_properties
        hH.is_variety (hH.ideal_at_zero a) (hH.ideal_at_infinity _)
    have hle : e ≤ (a₀ + b₀ + 1) * d := by
      have h2 : (2 * e : ℚ) = d := by rw [he]; ring
      have h2' : 2 * e = d := by exact_mod_cast h2
      nlinarith
    have hcoh := Desingularization.WeakFactorization.BirationalCobordism.Saturation.isCoherentIdeal_weightedPower
      Desingularization.WeakFactorization.CobordismEnds.subalgebraSpectrum_properties
      Desingularization.WeakFactorization.CobordismEnds.variety_properties
      Desingularization.WeakFactorization.CobordismEnds.idealSheaf_properties
      hH.is_variety hcohE (a₀ + b₀ + 1) d e hle
    exact (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.normalizedBlowup_eq_of_isPrincipalAt_pull
      Desingularization.WeakFactorization.CobordismEnds.subalgebraSpectrum_properties
      Desingularization.WeakFactorization.CobordismEnds.variety_properties
      Desingularization.WeakFactorization.CobordismEnds.idealSheaf_properties
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
      hH.is_variety hH.is_ideal hcoh hlow hup).symm
  · intro he
    exact quotient_eq_of_top_weight hH d e (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) hdiv) he
  · intro R hR
    obtain ⟨hRB, a₁, ha₁, -, -, h1, -⟩ := hR
    have ha0 : a₁ = 0 := by
      have : (a₁ : ℚ) < 1 := by linarith
      exact_mod_cast (show a₁ < 1 by exact_mod_cast this) |> Nat.lt_one_iff.mp
    subst ha0
    have hc := (Desingularization.WeakFactorization.CobordismEnds.zeroWeightLiesOverIdealChart (k := k))
      F Y I a₀ b₀ J0 Jinf D hH hD R hRB ha₁
    obtain ⟨RY, hRY, ho, t, ht, ht0, hz, hf⟩ := hc
    exact (hH.bad_locus R hRB).2 (Or.inr ⟨RY, hRY, ho, t, ht, ht0, hz, hf⟩)
  · exact one_mem_boundary_of_mem_top_slice hH

end Desingularization.WeakFactorization.CobordismEnds
