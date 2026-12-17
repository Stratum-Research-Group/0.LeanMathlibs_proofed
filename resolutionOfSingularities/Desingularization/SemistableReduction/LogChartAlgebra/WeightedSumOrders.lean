import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealSimplicial
import Desingularization.SemistableReduction.LogChartAlgebra.ImageLatticeStarShape
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones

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

theorem map_precompEquiv_eq_comap_symm {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    Λ.map (precompEquiv e) = Λ.comap (precompEquiv e.symm) := by
  ext μ
  rw [AddSubgroup.mem_map, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨l, hl, rfl⟩
    convert hl
    funext x
    simp [precompEquiv]
  · intro h
    exact ⟨precompEquiv e.symm μ, h, by funext x; simp [precompEquiv]⟩

theorem finiteIndex_map_precompEquiv_iff {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    (Λ.map (precompEquiv e)).FiniteIndex ↔ Λ.FiniteIndex := by
  rw [map_precompEquiv_eq_comap_symm]
  exact finiteIndex_comap_precompEquiv_iff e.symm Λ

theorem sum_ite_mem_eq_finsum {α : Type*} {S T : Set α} [Fintype T] [DecidablePred (· ∈ S)] (hST : S ⊆ T) (F : α → ℚ) :
    ∑ j : T, (if j.1 ∈ S then F j.1 else 0) = ∑ᶠ i : S, F i.1 := by
  have hS : S.Finite := (Set.toFinite T).subset hST
  have : Fintype S := hS.fintype
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j hj => ⟨j.1, (Finset.mem_filter.1 hj).2⟩) (fun i _ => ⟨i.1, hST i.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := NormalVarietyProperties.exists_chart_of_mem_variety hW hR
  exact ⟨A, hA, hRA⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.IsUnitIn R' u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

section
variable {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_isUnitIn_mul (hL : LocalToricStructure k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x := (hL.ordF K π ξ hp hc).2 u hu x

theorem ord_div (hL : LocalToricStructure k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ)
    (hm' : m' ∈ Desingularization.LogRegularModels.monomials π ξ) : ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hp hc).1 m hm m' hm').2.1

theorem ord_nonneg (hL : LocalToricStructure k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) :
    0 ≤ ord π ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricStructure k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ord π ξ m = 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.2

theorem ord_eq_of_isUnitIn_div (hL : LocalToricStructure k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ≠ 0)
    (hu : Desingularization.LogRegularModels.IsUnitIn ξ (m' / m)) : ord π ξ m' = ord π ξ m := by
  have : m' = m' / m * m := by field_simp
  rw [this, ord_isUnitIn_mul hL hp hc hu]
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices
