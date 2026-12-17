import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
universe u
namespace Desingularization.LogResolution.PushedBall
namespace LaurentMonomial
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

end LaurentMonomial
end Desingularization.LogResolution.PushedBall
