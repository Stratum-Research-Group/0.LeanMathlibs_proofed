import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.FractionNorm
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.SeminormEqFractionNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.PointOfTiltPoint
section

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.tiltPoint_seminorm_nonneg (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb) (x : Kb) : 0 ≤ τ.seminorm x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.pointOfTiltPoint (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb) (hlin : τ.IsLinearOverBase) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb where
  R := τ.R
  v := τ.seminorm
  junk x hx := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm; rw [dif_neg hx]
  nonneg := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.tiltPoint_seminorm_nonneg τ
  one := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ τ.R.one_mem]
    have e : τ.η ⟨1, τ.R.one_mem⟩ = 1 := map_one τ.η
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.fractionNorm_one]; rfl
  mul x hx y hy := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ (τ.R.mul_mem hx hy), _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hy]
    have e : τ.η ⟨x * y, τ.R.mul_mem hx hy⟩ = τ.η ⟨x, hx⟩ * τ.η ⟨y, hy⟩ := map_mul τ.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.fractionNorm_mul, NNReal.coe_mul]
  add x hx y hy := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ (τ.R.add_mem hx hy), _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hy]
    have e : τ.η ⟨x + y, τ.R.add_mem hx hy⟩ = τ.η ⟨x, hx⟩ + τ.η ⟨y, hy⟩ := map_add τ.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e]
    exact (NNReal.coe_le_coe.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.fractionNorm_add_le_max _ _)).trans_eq (NNReal.coe_max _ _)
  triv c := by
    have hm : algebraMap kb Kb c ∈ τ.R := τ.R.algebraMap_mem c
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hm, hlin c hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]
    exact_mod_cast Vp.le_one _
  supp x hx := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm τ hx, NNReal.coe_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_zero_iff]
    exact τ.ker ⟨x, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.tiltPoint_over_pointOfTiltPoint (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb) (hlin : τ.IsLinearOverBase) : τ.LiesOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.pointOfTiltPoint τ hlin) :=
  ⟨rfl, fun _ => rfl⟩

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.PointOfTiltPoint
