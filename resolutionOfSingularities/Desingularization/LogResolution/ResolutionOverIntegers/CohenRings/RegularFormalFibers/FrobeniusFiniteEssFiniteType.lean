import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace RegularLocusOpen

universe u

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_finite_of_finiteType_range (A : Type u) [CommRing A] [CharP A p]
    (h : Algebra.FiniteType (frobenius A p).range A) : (frobenius A p).Finite := by
  have : Algebra.IsIntegral (frobenius A p).range A := by
    constructor
    intro x
    refine IsIntegral.of_pow (n := p) hp.out.pos ?_
    have hx : x ^ p ∈ (frobenius A p).range := ⟨x, by simp [frobenius_def]⟩
    have : x ^ p = algebraMap (frobenius A p).range A ⟨x ^ p, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hfin : Module.Finite (frobenius A p).range A := Algebra.IsIntegral.finite
  have h1 : (algebraMap (frobenius A p).range A).Finite := RingHom.finite_algebraMap.mpr hfin
  have h2 : (frobenius A p).rangeRestrict.Finite :=
    RingHom.Finite.of_surjective _ (frobenius A p).rangeRestrict_surjective
  have := h1.comp h2
  convert this using 1
  ext x; rfl

theorem exists_finset_forall_mem_span_frobenius_range (k : Type u) [Field k] [CharP k p] (hk : (frobenius k p).Finite) :
    ∃ β : Finset k, ∀ c : k, c ∈ Submodule.span (frobenius k p).range (β : Set k) := by
  have hk' : ((algebraMap (frobenius k p).range k).comp (frobenius k p).rangeRestrict).Finite := by
    convert hk using 1
    ext x; rfl
  have h1 := RingHom.Finite.of_comp_finite hk'
  rw [RingHom.finite_algebraMap] at h1
  obtain ⟨β, hβ⟩ := h1.fg_top
  exact ⟨β, fun c => hβ ▸ Submodule.mem_top⟩

theorem frobenius_finite_of_essFiniteType (k A : Type u) [Field k] [CommRing A] [Algebra k A] [CharP k p] [CharP A p]
    [hA : Algebra.EssFiniteType k A] (hk : (frobenius k p).Finite) : (frobenius A p).Finite := by
  classical
  obtain ⟨β, hβ⟩ := exists_finset_forall_mem_span_frobenius_range k hk
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).mp hA
  apply frobenius_finite_of_finiteType_range
  set T := Algebra.adjoin (frobenius A p).range ((σ ∪ β.image (algebraMap k A) : Finset A) : Set A) with hT
  have hpow : ∀ y : A, y ^ p ∈ T := fun y => by
    have hx : y ^ p ∈ (frobenius A p).range := ⟨y, by simp [frobenius_def]⟩
    have : y ^ p = algebraMap (frobenius A p).range A ⟨y ^ p, hx⟩ := rfl
    rw [this]; exact T.algebraMap_mem _
  have hk1 : ∀ c : k, algebraMap k A c ∈ T := by
    intro c
    induction hβ c using Submodule.span_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul r x _ hx =>
      obtain ⟨d, hd⟩ := r.2
      have : algebraMap k A (r • x) = (algebraMap k A d) ^ p * algebraMap k A x := by
        show algebraMap k A ((r : k) * x) = _
        rw [map_mul, ← hd, frobenius_def, map_pow]
      rw [this]
      exact T.mul_mem (hpow _) hx
  have hadj : ∀ y ∈ Algebra.adjoin k (σ : Set A), y ∈ T := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp [hx])
    | algebraMap c => exact hk1 c
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  refine ⟨⟨σ ∪ β.image (algebraMap k A), ?_⟩⟩
  rw [← hT, eq_top_iff]
  intro x _
  obtain ⟨t, ht, htu, hxt⟩ := hσ x
  obtain ⟨u, rfl⟩ := htu
  have : x = (x * u) * (u : A) ^ (p - 1) * ((u⁻¹ : Aˣ) : A) ^ p := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
    have hu0 : ∀ q : ℕ, u ^ q * u⁻¹ ^ (q + 1) = u⁻¹ := fun q => by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul]
    have hu : u ^ (p - 1) * u⁻¹ ^ p = u⁻¹ := by
      have := hu0 (p - 1)
      rwa [← hp1] at this
    have hu' : (u : A) ^ (p - 1) * ((u⁻¹ : Aˣ) : A) ^ p = ((u⁻¹ : Aˣ) : A) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu]
    rw [mul_assoc (x * u), hu', mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact T.mul_mem (T.mul_mem (hadj _ hxt) (T.pow_mem (hadj _ ht) _)) (hpow _)
end

end RegularLocusOpen
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
