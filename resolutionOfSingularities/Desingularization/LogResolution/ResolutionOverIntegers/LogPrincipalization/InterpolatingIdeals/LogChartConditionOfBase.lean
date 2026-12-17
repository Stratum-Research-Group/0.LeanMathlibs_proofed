import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

namespace TeichmullerRescaledMonomial

theorem mul_pow_sub_one_mul_prod_erase_eq_prod_pow {S : Type*} [CommRing S] {n : ℕ} (t : Fin n → S) (α : Fin n → ℕ) (i : Fin n) (hi : 1 ≤ α i) :
    t i * (t i ^ (α i - 1) * ∏ l ∈ Finset.univ.erase i, t l ^ α l) = ∏ l, t l ^ α l := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l => t l ^ α l) (Finset.mem_univ i), ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hi]

end TeichmullerRescaledMonomial
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
