import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarShape
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones

def intCastAddHom (C' : Type*) : (C' → ℤ) →+ (C' → ℚ) where
  toFun μ ξ := (μ ξ : ℚ)
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp

def weightedSumAddHom {C C' : Type*} [Fintype C] (Φ : C' → C → ℚ) : (C → ℤ) →+ (C' → ℚ) where
  toFun l ξ := ∑ j, Φ ξ j * (l j : ℚ)
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add, Finset.sum_add_distrib]

theorem intCastAddHom_injective (C' : Type*) : Function.Injective (intCastAddHom C') := fun a b h => funext fun ξ => by
  have := congrFun h ξ
  simpa [intCastAddHom] using this

theorem isImageLattice_closure_of_generators {C C' α : Type*} [Fintype C] {Φ : C' → C → ℚ} {M M' : Set α} {f : α → C → ℤ}
    {f' : α → C' → ℤ} (h1 : ∀ m ∈ M, m ∈ M' ∧ weightedSumAddHom Φ (f m) = intCastAddHom C' (f' m))
    (h2 : ∀ m' ∈ M', ∃ m₁ ∈ M, ∃ m₂ ∈ M, f' m' = f' m₁ - f' m₂) :
    IsImageLattice (AddSubgroup.closure (f '' M)) Φ (AddSubgroup.closure (f' '' M')) := by
  have heq : (AddSubgroup.closure (f' '' M')).map (intCastAddHom C') =
      (AddSubgroup.closure (f '' M)).map (weightedSumAddHom Φ) := by
    rw [AddMonoidHom.map_closure, AddMonoidHom.map_closure]
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
      obtain ⟨m₁, h₁, m₂, h₂, he⟩ := h2 m' hm'
      rw [he, map_sub, ← (h1 m₁ h₁).2, ← (h1 m₂ h₂).2]
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨f m₁, ⟨m₁, h₁, rfl⟩, rfl⟩)
        (AddSubgroup.subset_closure ⟨f m₂, ⟨m₂, h₂, rfl⟩, rfl⟩)
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      rw [(h1 m hm).2]
      exact AddSubgroup.subset_closure ⟨f' m, ⟨m, (h1 m hm).1, rfl⟩, rfl⟩
  intro μ
  constructor
  · intro hμ
    have : intCastAddHom C' μ ∈ (AddSubgroup.closure (f '' M)).map (weightedSumAddHom Φ) :=
      heq ▸ AddSubgroup.mem_map_of_mem _ hμ
    obtain ⟨l, hl, he⟩ := AddSubgroup.mem_map.1 this
    exact ⟨l, hl, fun ξ => (congrFun he ξ).symm⟩
  · rintro ⟨l, hl, he⟩
    have : intCastAddHom C' μ ∈ (AddSubgroup.closure (f' '' M')).map (intCastAddHom C') := by
      rw [heq]
      exact AddSubgroup.mem_map.2 ⟨l, hl, funext fun ξ => (he ξ).symm⟩
    obtain ⟨μ', hμ', he'⟩ := AddSubgroup.mem_map.1 this
    rwa [intCastAddHom_injective C' he'] at hμ'

theorem map_precompEquivAddHom_eq_comap_symm {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    Λ.map (precompEquivAddHom e) = Λ.comap (precompEquivAddHom e.symm) := by
  ext μ
  rw [AddSubgroup.mem_map, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨l, hl, rfl⟩
    convert hl
    funext x
    simp [precompEquivAddHom]
  · intro h
    exact ⟨precompEquivAddHom e.symm μ, h, by funext x; simp [precompEquivAddHom]⟩

theorem finiteIndex_map_precompEquivAddHom_iff {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    (Λ.map (precompEquivAddHom e)).FiniteIndex ↔ Λ.FiniteIndex := by
  rw [map_precompEquivAddHom_eq_comap_symm]
  exact finiteIndex_comap_precompEquivAddHom_iff e.symm Λ

theorem sum_ite_mem_eq_finsum_of_subset {α : Type*} {S T : Set α} [Fintype T] [DecidablePred (· ∈ S)] (hST : S ⊆ T)
    (F : α → ℚ) :
    ∑ j : T, (if j.1 ∈ S then F j.1 else 0) = ∑ᶠ i : S, F i.1 := by
  have hS : S.Finite := (Set.toFinite T).subset hST
  have : Fintype S := hS.fintype
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j hj => ⟨j.1, (Finset.mem_filter.1 hj).2⟩) (fun i _ => ⟨i.1, hST i.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isChartPoint_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := VarietyProperties.exists_chart_mem_spec_subset hW hR
  exact ⟨A, hA, hRA⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {u : K} (hu : IsUnitIn R u) : IsUnitIn R' u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
