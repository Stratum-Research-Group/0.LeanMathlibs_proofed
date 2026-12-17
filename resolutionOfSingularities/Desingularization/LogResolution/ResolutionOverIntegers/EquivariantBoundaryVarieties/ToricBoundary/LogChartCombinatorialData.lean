import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChartCombinatorics
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarIdealCoherence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

open Classical in
theorem weightedOrderSum_eq_sum_fin {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (w : components V π η → ℚ) (x : K)
    {S : Set (Subalgebra k K)} (hsub : components V π η ⊆ S) {n : ℕ} (f : Fin n → Subalgebra k K)
    (hinj : Function.Injective f) (hsurj : ∀ ξ ∈ S, ∃ i, f i = ξ) :
    weightedOrderSum V π η w x = ∑ i, (if h : f i ∈ components V π η then w ⟨f i, h⟩ * (ord π (f i) x : ℚ) else 0) := by
  classical
  let G : Subalgebra k K → ℚ := fun ξ => if h : ξ ∈ components V π η then w ⟨ξ, h⟩ * (ord π ξ x : ℚ) else 0
  have e1 : weightedOrderSum V π η w x = ∑ᶠ ξ ∈ components V π η, G ξ := by
    unfold weightedOrderSum
    rw [← finsum_set_coe_eq_finsum_mem]
    exact finsum_congr fun ξ => by simp [G, ξ.2]
  have e2 : ∑ᶠ ξ ∈ components V π η, G ξ = ∑ᶠ ξ ∈ Set.range f, G ξ := by
    apply finsum_mem_inter_support_eq
    ext ξ
    simp only [Set.mem_inter_iff, Function.mem_support]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hsurj ξ (hsub h1), h2⟩
    · rintro ⟨-, h2⟩
      refine ⟨?_, h2⟩
      by_contra h
      exact h2 (by simp [G, h])
  rw [e1, e2, finsum_mem_range hinj, finsum_eq_sum_of_fintype]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
