import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SpanInIdealOperations
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_comap_iff {S : Subalgebra k K'} {f : K} : IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isLocalSubalgebra_comap {S : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra S) : BirationalSubalgebras.IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases h _ hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i).2 a)
  · exact Or.inr ((isUnitIn_comap_iff i).2 (by simpa using a))

theorem dominates_comap {S : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates S (R.map i)) : Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x ⟨hx, hn⟩ => ⟨h.1 ⟨x, hx, rfl⟩, fun hu => ?_⟩⟩
  have hm : i x ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨x, hx, rfl⟩, fun hu' => hn ⟨hx, ?_, ?_⟩⟩
    · exact fun e => hu'.2.1 (by simp [e])
    · obtain ⟨y, hy, e⟩ := hu'.2.2
      rw [← map_inv₀] at e
      rwa [← i.injective e]
  exact (h.2 hm).2 ((isUnitIn_comap_iff i).1 hu)

theorem dominates_map {S : Subalgebra k K} {R : Subalgebra k K} (h : Dominates S R) : Dominates (S.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, fun x ⟨⟨y, hy, e⟩, hn⟩ => ?_⟩
  subst e
  refine ⟨⟨y, h.1 hy, rfl⟩, fun hu => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ?_⟩⟩
  obtain ⟨z, hz, e⟩ := hu.2.2
  have hyn : y ∈ nonUnitsIn R := ⟨hy, fun hu' => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ⟨y⁻¹, hu'.2.2, map_inv₀ i y⟩⟩⟩
  exact absurd ⟨h.1 hy, fun e0 => hu.2.1 (by simp [e0]), by rw [← map_inv₀] at e; rw [← i.injective e]; exact hz⟩ (h.2 hyn).2

theorem map_mem_spanIn_image {R : Subalgebra k K} {S : Subalgebra k K'} (h : R.map i ≤ S) {G : Set K} {x : K}
    (hx : x ∈ spanIn R G) : i x ∈ spanIn S (i '' G) := by
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have hr : i r ∈ S := h ⟨r, r.2, rfl⟩
    have e : i (r • a) = (⟨i r, hr⟩ : S) • i a := by
      show i ((r : K) * a) = i r * i a
      exact map_mul i _ _
    rw [e]; exact smul_mem _ _ ha

theorem spanIn_image_eq_singleton_of_eq {R : Subalgebra k K} {S : Subalgebra k K'} (h : R.map i ≤ S) {G : Set K} {a : K}
    (e : spanIn R G = spanIn R {a}) : spanIn S (i '' G) = spanIn S {i a} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨g, hg, rfl⟩
    have h1 : g ∈ spanIn R {a} := by rw [← e]; exact mem_spanIn_of_mem hg
    simpa [Set.image_singleton] using map_mem_spanIn_image i h h1
  · apply spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff]
    have h1 : a ∈ spanIn R G := by rw [e]; exact mem_spanIn_singleton_self R a
    exact map_mem_spanIn_image i h h1

theorem pullbackIdeal_apply_eq_spanIn_image (hv : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hd : Dominates z (R₀.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J z = spanIn z (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    have := hv.dom_eq hX hR h₀ (isLocalSubalgebra_comap i hz) (dominates_comap i hdR) (dominates_comap i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h₀, hd, f, hf, rfl⟩
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem pullback_principalIdeal {W : BirationalSpace k K} {S R₀ : Subalgebra k K} (h0 : R₀ ∈ W) (hd : Dominates S R₀) (f : K) :
    pullback W (principalIdeal f) S = spanIn S {f} := by
  unfold pullback
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset; rintro g ⟨R, -, hd', hg⟩
    exact spanIn_subset_of_le hd'.1 hg
  · apply spanIn_subset_spanIn_of_subset; rw [Set.singleton_subset_iff]
    exact mem_spanIn_of_mem ⟨R₀, h0, hd, mem_spanIn_singleton_self _ f⟩

theorem one_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) : (1 : K) ∈ monomials π z :=
  ⟨z.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨⟨f, h hf⟩, by simp⟩⟩⟩

theorem principalIdeal_mul (a b : K) : principalIdeal (k := k) (a * b) = mulIdeal (principalIdeal a) (principalIdeal b) := by
  funext R
  rw [mulIdeal_apply_eq_spanIn_mul (G := {a}) (H := {b}) rfl rfl, Set.singleton_mul_singleton]; rfl

theorem principalIdeal_one : principalIdeal (k := k) (1 : K) = fun (R : Subalgebra k K) => (R : Set K) := by
  funext R; exact spanIn_one
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
