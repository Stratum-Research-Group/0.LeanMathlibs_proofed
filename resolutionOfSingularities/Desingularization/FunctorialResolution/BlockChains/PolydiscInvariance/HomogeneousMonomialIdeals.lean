import Desingularization.SemistableReduction.PolydiscInvariance.HomogeneousMonomialIdeals
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.EmptyChainCongruences
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K)

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.spanIn_image_mul_monomial_eq_mulIdeal (R : Subalgebra k B.K) (a : ι → ℕ) :
    Desingularization.LogRegularModels.spanIn R ((fun g => g * _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a) '' pullAlong i A.space (J a) R) = mulIdeal (pullAlong i A.space (J a)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a)) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro x ⟨g, hg, rfl⟩
    exact subset_spanIn R _ ⟨g, hg, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a, subset_spanIn R _ rfl, rfl⟩
  · apply spanIn_subset_spanIn_of_subset
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hx2
    have e : x1 * (r * _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a) = (r * x1) * _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a := by ring
    rw [e]
    exact subset_spanIn R _ ⟨r * x1, mul_mem_spanIn hr hx1, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.homogeneousIdeal_singleton_apply (R : Subalgebra k B.K) (a : ι → ℕ) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v {a} J R = mulIdeal (pullAlong i A.space (J a)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a)) R := by
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal
  rw [← _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.spanIn_image_mul_monomial_eq_mulIdeal]
  congr 1
  ext x
  simp [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.homogeneousIdeal_cons_apply (R : Subalgebra k B.K) (a : ι → ℕ) (D : Finset (ι → ℕ)) (h : a ∉ D) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v (Finset.cons a D h) J R = addIdeal (mulIdeal (pullAlong i A.space (J a)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a))) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D J) R := by
  show Desingularization.LogRegularModels.spanIn R _ = Desingularization.LogRegularModels.spanIn R (_ ∪ _)
  rw [← _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.spanIn_image_mul_monomial_eq_mulIdeal]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    rcases Finset.mem_cons.1 hd with rfl | hd
    · exact subset_spanIn R _ (Or.inl (subset_spanIn R _ hxd))
    · exact subset_spanIn R _ (Or.inr (subset_spanIn R _ (Set.mem_biUnion hd hxd)))
  · apply spanIn_subset_spanIn_of_subset
    rintro x (hx | hx)
    · refine spanIn_subset_spanIn_of_subset (fun y hy => subset_spanIn R _ ?_) hx
      exact Set.mem_biUnion (Finset.mem_cons_self a D) hy
    · refine spanIn_subset_spanIn_of_subset (fun y hy => subset_spanIn R _ ?_) hx
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨d, hd, hyd⟩ := hy
      exact ⟨d, Finset.mem_cons.2 (Or.inr hd), hyd⟩
end

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
