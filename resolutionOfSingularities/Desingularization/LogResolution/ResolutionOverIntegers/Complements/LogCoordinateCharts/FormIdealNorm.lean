import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormPlusPowIdealCoherent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise
universe u

namespace FormPlusPowIdeal
variable {Λ : Type u} [CommRing Λ]

theorem toFun_pow {K : Type u} [Field K] [Algebra Λ K] {w : LocalSeminorm Λ K} {z : K} (hz : z ∈ w.R) :
    ∀ n : ℕ, w.v (z ^ n) = w.v z ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hz n) _ hz, toFun_pow hz n, pow_succ]

theorem toFun_le_pow_of_mem_pow {K : Type u} [Field K] [Algebra Λ K] {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hc : w.IsCentredAt R)
    {T : Set K} (hT : T ⊆ (R : Set K)) {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ z ∈ T, w.v z ≤ P) :
    ∀ n : ℕ, ∀ z ∈ T ^ n, w.v z ≤ P ^ n
  | 0 => by
    intro z hz
    rw [pow_zero, Set.mem_one] at hz
    subst hz
    simp [w.one]
  | n + 1 => by
    rw [pow_succ]
    rintro z ⟨a, ha, c, hc', rfl⟩
    rw [w.mul _ (hc.1 (pow_subset_of_subset hT n ha)) _ (hc.1 (hT hc')), pow_succ]
    exact mul_le_mul (toFun_le_pow_of_mem_pow hc hT hP0 hP n a ha) (hP c hc') (w.nonneg _) (pow_nonneg hP0 n)

end FormPlusPowIdeal

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
