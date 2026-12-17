import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TubeTopology
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalPullbackOfProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
open scoped Pointwise
universe u
namespace RatioLevelIdeal
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (Domination.spanIn_mono h S)
  · exact spanIn_mono (subset_spanIn S)

theorem idealPow_eq_spanIn_pow {I : IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : I R = spanIn R {g}) (n : ℕ) :
    idealPow I n R = spanIn R {g ^ n} := by
  show ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) = (Submodule.span R {g ^ n} : Set K)
  rw [h]; unfold spanIn; rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem idealMul_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (hI : I R = spanIn R {a})
    (hJ : J R = spanIn R {b}) : idealMul I J R = spanIn R {a * b} := by
  show spanIn R {f | ∃ x ∈ I R, ∃ y ∈ J R, f = x * y} = _
  rw [hI, hJ]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro f ⟨x, hx, y, hy, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.mp hx
    obtain ⟨d, hd, rfl⟩ := mem_spanIn_singleton.mp hy
    exact mem_spanIn_singleton.mpr ⟨c * d, R.mul_mem hc hd, by ring⟩
  · apply spanIn_mono
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    exact ⟨a, subset_spanIn _ rfl, b, subset_spanIn _ rfl, hf⟩

theorem pullback_eq_spanIn_of_dominates (hi : IdealSheafProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {L : IdealSheaf k K} {R₀ R R' : Subalgebra k K}
    (hR₀ : R₀ ∈ X) (hL : IsLocalSubalgebra R) (hL' : IsLocalSubalgebra R') (hd : Dominates R R₀) (hd' : Dominates R' R) :
    pullback X L R' = spanIn R' (pullback X L R) := by
  rw [hi.pull_at hX hR₀ hL' (Domination.dominates_trans hd' hd), hi.pull_at hX hR₀ hL hd, spanIn_spanIn_of_le hd'.1]

theorem isPrincipalAt_pullback_of_dominates (hi : IdealSheafProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {L : IdealSheaf k K} {R₀ R R' : Subalgebra k K}
    (hR₀ : R₀ ∈ X) (hL : IsLocalSubalgebra R) (hL' : IsLocalSubalgebra R') (hd : Dominates R R₀) (hd' : Dominates R' R)
    (hp : IsPrincipalAt (pullback X L) R) : IsPrincipalAt (pullback X L) R' := by
  obtain ⟨g, hg⟩ := hp
  exact ⟨g, by rw [pullback_eq_spanIn_of_dominates hi hX hR₀ hL hL' hd hd', hg, spanIn_spanIn_of_le hd'.1]⟩

end RatioLevelIdeal
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
