import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DominatesMapComap
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def chartGenerators (i : K →ₐ[k] K') (R : Subalgebra k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Set K' :=
  (R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R

def cubeChart (i : K →ₐ[k] K') (R : Subalgebra k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  GlobalPresentations.normalization (Algebra.adjoin k (chartGenerators i R π v N))

theorem mem_monomialCube {i : K →ₐ[k] K'} {V : BirationalSpace k K} {π : IdealSheaf k K} {v : ι → K'} {N : ι → ℕ} {R' : Subalgebra k K'} :
    R' ∈ monomialCube i V π v N ↔ ∃ R ∈ V, Dominates R' (R.map i) ∧ R' ∈ spec (cubeChart i R π v N) := Iff.rfl

variable {i : K →ₐ[k] K'} {R : Subalgebra k K} {π : IdealSheaf k K} {v : ι → K'} {N : ι → ℕ}

theorem adjoin_chartGenerators_le {T : Subalgebra k K'} (h1 : ∀ x ∈ R, i x ∈ T) (h2 : ∀ a, v a ∈ T)
    (h3 : ∀ a, ∀ f ∈ powIdeal π (N a) R, i f / v a ∈ T) : Algebra.adjoin k (chartGenerators i R π v N) ≤ T := by
  rw [Algebra.adjoin_le_iff]
  rintro y ((hy | ⟨a, rfl⟩) | hy)
  · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h1 x hx
  · exact h2 a
  · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hy
    exact h3 a f hf

theorem map_mem_adjoin_chartGenerators {x : K} (hx : x ∈ R) : i x ∈ Algebra.adjoin k (chartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))

theorem v_mem_adjoin_chartGenerators (a : ι) : v a ∈ Algebra.adjoin k (chartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))

theorem div_mem_adjoin_chartGenerators (a : ι) {f : K} (hf : f ∈ powIdeal π (N a) R) : i f / v a ∈ Algebra.adjoin k (chartGenerators i R π v N) :=
  Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, f, hf, rfl⟩))

theorem adjoin_chartGenerators_le_cubeChart : Algebra.adjoin k (chartGenerators i R π v N) ≤ cubeChart i R π v N := NormalizedBlowupProperties.le_normalization _

theorem powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton {J : IdealSheaf k K} {g : K} (hg : J R = spanIn R {g}) (n : ℕ) : powIdeal J n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [hg]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem map_mem_spanIn_image {R' : Subalgebra k K'} (hR : ∀ r ∈ R, i r ∈ R') {S : Set K} {x : K}
    (hx : x ∈ spanIn R S) : i x ∈ spanIn R' (i '' S) := by
  unfold spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r y _ ih =>
    have := Submodule.smul_mem _ (⟨i r, hR r r.2⟩ : R') ih
    rw [Subalgebra.smul_def] at this ⊢
    simpa [map_mul] using this

theorem spanIn_image_spanIn_singleton {R' : Subalgebra k K'} (hR : ∀ r ∈ R, i r ∈ R') (g : K) :
    spanIn R' (i '' spanIn R {g}) = spanIn R' {i g} := by
  apply Set.Subset.antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := map_mem_spanIn_image (R' := R') hR hx
    rwa [Set.image_singleton] at this
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨g, Submodule.subset_span rfl, rfl⟩

theorem isValuationSubalgebra_comap {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap i) := by
  intro x
  rcases hO (i x) with h1 | h1
  · exact Or.inl h1
  · right
    show i x⁻¹ ∈ O
    rw [map_inv₀]
    exact h1

theorem map_mem_of_dominates {R' : Subalgebra k K'} (hd : Dominates R' (R.map i)) : ∀ r ∈ R, i r ∈ R' :=
  fun r hr => hd.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
