import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.TorusFamilies.TorificChartMonoidSplitting
namespace Desingularization.LogResolution.Torification

theorem torificationLatticeSplitting : TorificationLatticeSplitting := by
  intro r c M Q a₀ wt q m₁ hfg hsat hgen ha₀ hunit hM hq hm₁ hm₁2 hw₁
  refine ⟨?_, ?_, ?_⟩
  · exact TorificationLatticeSplitting.exists_isSplitWithOrderUnit_ker hfg hsat hgen wt q M hq hM
  · exact fun l => TorificationLatticeSplitting.exists_finite_residues_extendedMonoid_weight hfg wt q M hq hM l
  · exact fun g hgl => TorificationLatticeSplitting.isSplitWithOrderUnit_torificChartMonoid_and_ker hfg hgen ha₀ hunit hM hq hm₁ hm₁2 hw₁ g hgl

end Desingularization.LogResolution.Torification
