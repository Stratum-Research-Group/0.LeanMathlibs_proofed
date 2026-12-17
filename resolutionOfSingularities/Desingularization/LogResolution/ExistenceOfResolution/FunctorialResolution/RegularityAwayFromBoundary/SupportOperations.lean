import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.LocalWeightMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) {S : Set Y}
    (h : (I.support : Set Y) ⊆ S) : ((I.comap f).support : Set X) ⊆ f.base ⁻¹' S := by
  intro x hx
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage] at hx
  exact h hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) [QuasiCompact f] {S : Set Y}
    (hS : IsClosed S) (h : (I.support : Set X) ⊆ f.base ⁻¹' S) : ((I.map f).support : Set Y) ⊆ S := by
  rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
  exact closure_minimal (Set.image_subset_iff.mpr h) hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset {X : Scheme.{u}} (I J : X.IdealSheafData) {S : Set X} (hI : (I.support : Set X) ⊆ S)
    (hJ : (J.support : Set X) ⊆ S) : ((I * J).support : Set X) ⊆ S := by
  rw [Scheme.IdealSheafData.support_mul]
  simpa using Set.union_subset hI hJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) {S : Set X} (hI : (I.support : Set X) ⊆ S) :
    ((I ^ n).support : Set X) ⊆ S := by
  rcases n with _ | n
  · rw [pow_zero]
    show ((⊤ : X.IdealSheafData).support : Set X) ⊆ S
    rw [Scheme.IdealSheafData.support_top]
    simp
  · rw [Scheme.IdealSheafData.support_pow_succ]
    exact hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_prod_subset {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) {S : Set X}
    (h : ∀ i, ((I i).support : Set X) ⊆ S) : ((∏ i ∈ s, I i).support : Set X) ⊆ S :=
  Finset.prod_induction I (fun J => (J.support : Set X) ⊆ S) (fun a b ha hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset a b ha hb)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset ⊤ 0 (by simp [Scheme.IdealSheafData.support_top])) (fun i _ => h i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
