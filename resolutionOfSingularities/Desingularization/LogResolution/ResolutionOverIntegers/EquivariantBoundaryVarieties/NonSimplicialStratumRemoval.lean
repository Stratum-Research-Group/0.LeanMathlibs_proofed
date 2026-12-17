import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SimplicialityUnderDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

namespace StarShape
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem finiteIndex_of_subsingleton {C : Type*} [Subsingleton C] (Λ : AddSubgroup (C → ℤ))
    (h : ∀ ξ, ∃ l ∈ Λ, l ξ = 1) : Λ.FiniteIndex := by
  have : Λ = ⊤ := by
    rw [eq_top_iff]; intro μ _
    by_cases hC : Nonempty C
    · obtain ⟨ξ⟩ := hC
      obtain ⟨l, hl, h1⟩ := h ξ
      have : μ = μ ξ • l := by funext x; rw [Subsingleton.elim x ξ]; simp [h1]
      rw [this]; exact AddSubgroup.zsmul_mem _ hl _
    · have : μ = 0 := funext fun x => absurd ⟨x⟩ hC
      rw [this]; exact Λ.zero_mem
  rw [this]; exact ⟨by simp⟩

theorem isSimplicial_of_monomialLattice_eq_top (hI : IdealSheafProperties k) {V : PointSpace k K} {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hle : R ≤ η) (htop : monomialLattice V π R = ⊤) :
    IsSimplicial V π η := by
  classical
  have hsub : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hle.trans hx.2.1, hx.2.2⟩
  let res : (components V π R → ℤ) →+ (components V π η → ℤ) :=
    { toFun := fun l x => l ⟨x.1, hsub x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hle' : (monomialLattice V π R).map res ≤ monomialLattice V π η := by
    show (AddSubgroup.closure (tropicalization V π R '' boundaryMonoid π R)).map res ≤ _
    rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨m, boundaryMonoid_subset_of_le hI hV hπ hR hη hle hm, rfl⟩
  have : monomialLattice V π η = ⊤ := by
    rw [eq_top_iff]; intro μ _
    apply hle'
    refine AddSubgroup.mem_map.2 ⟨fun x => if h : x.1 ∈ components V π η then μ ⟨x.1, h⟩ else 0,
      by rw [htop]; trivial, ?_⟩
    funext x; simp [res, x.2]
  unfold IsSimplicial; rw [this]; exact ⟨by simp⟩

end StarShape

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
