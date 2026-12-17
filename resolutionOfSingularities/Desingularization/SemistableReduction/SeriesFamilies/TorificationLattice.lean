import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TorificationChartMonoidSplit
namespace Desingularization.SemistableReduction.BallFamilies

theorem torificationLatticeSplits : TorificationLatticeSplits := by
  intro r c M Q a₀ wt q m₁ hfg hsat hgen ha₀ hunit hM hq hm₁ hm₁2 hw₁
  refine ⟨?_, ?_, ?_⟩
  · exact TorificationLatticeSplits.exists_isSplitWithOrderUnit_ker hfg hsat hgen wt q M hq hM
  · exact fun l => TorificationLatticeSplits.exists_finite_weight_representatives hfg wt q M hq hM l
  · exact fun g hgl => TorificationLatticeSplits.isSplitWithOrderUnit_torificChartMonoid hfg hgen ha₀ hunit hM hq hm₁ hm₁2 hw₁ g hgl

end Desingularization.SemistableReduction.BallFamilies
