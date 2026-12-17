import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.EmptyChain
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (J : (ι → ℕ) → IdealSheaf k A.K)

def monomial (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem spanIn_image_mul_monomial_eq_mulIdeal (R : Subalgebra k B.K) (a : ι → ℕ) :
    spanIn R ((fun g => g * monomial v a) '' pullbackIdeal i A.space (J a) R) = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨g, hg, rfl⟩
    exact subset_spanIn R _ ⟨g, hg, monomial v a, subset_spanIn R _ rfl, rfl⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx2
    have : x1 * (r * monomial v a) = (r * x1) * monomial v a := by ring
    rw [this]
    exact subset_spanIn R _ ⟨r * x1, mul_mem_spanIn hr hx1, rfl⟩

theorem monomialIdealSum_singleton (R : Subalgebra k B.K) (a : ι → ℕ) :
    monomialIdealSum A B i v {a} J R = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  unfold monomialIdealSum
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  congr 1
  ext x; simp [monomial]

theorem monomialIdealSum_cons (R : Subalgebra k B.K) (a : ι → ℕ) (D : Finset (ι → ℕ)) (h : a ∉ D) :
    monomialIdealSum A B i v (Finset.cons a D h) J R = addIdeal (mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a))) (monomialIdealSum A B i v D J) R := by
  show spanIn R _ = spanIn R (_ ∪ _)
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    rcases Finset.mem_cons.1 hd with rfl | hd
    · exact subset_spanIn R _ (Or.inl (subset_spanIn R _ hxd))
    · exact subset_spanIn R _ (Or.inr (subset_spanIn R _ (Set.mem_biUnion hd hxd)))
  · apply spanIn_subset_of_subset_spanIn
    rintro x (hx | hx)
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      exact Set.mem_biUnion (Finset.mem_cons_self a D) hy
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨d, hd, hyd⟩ := hy
      exact ⟨d, Finset.mem_cons.2 (Or.inr hd), hyd⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
