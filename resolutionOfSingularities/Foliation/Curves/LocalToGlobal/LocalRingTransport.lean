import Foliation.Curves.LocalToGlobal.LocalToGlobalMissingLinks

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels

section Transfer

variable {k L E : Type u} [Field k] [Field L] [Algebra k L] [Field E] [Algebra k E]
  (j : L →+* E) (O : Subalgebra k L) (P : Subalgebra k E)
  (hOP : ∀ z, z ∈ O ↔ j z ∈ P) (hsurj : ∀ p ∈ P, ∃ z, j z = p)

theorem isUnit_subalgebra_iff {F : Type u} [Field F] [Algebra k F] {H : Subalgebra k F} (h : H) :
    IsUnit h ↔ (h : F) ≠ 0 ∧ (h : F)⁻¹ ∈ H := by
  constructor
  · intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 : (h : F) * (b : F) = 1 := by
      have := congrArg (fun x : H => (x : F)) hb; simpa using this
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]; exact b.2
  · rintro ⟨h0, hi⟩
    refine IsUnit.of_mul_eq_one ⟨_, hi⟩ ?_
    apply Subtype.ext; show (h : F) * (h : F)⁻¹ = 1; exact mul_inv_cancel₀ h0

theorem isNonunitIn_iff_not_isUnit {F : Type u} [Field F] [Algebra k F] {H : Subalgebra k F} (h : H) :
    IsNonunitIn (H : Set F) (h : F) ↔ ¬ IsUnit h := by
  rw [isUnit_subalgebra_iff]; unfold IsNonunitIn; tauto

include hOP hsurj

noncomputable def equivOfEmbedding : O ≃+* P where
  toFun z := ⟨j z, (hOP z).1 z.2⟩
  invFun p := ⟨(hsurj p p.2).choose, (hOP _).2 (by rw [(hsurj p p.2).choose_spec]; exact p.2)⟩
  left_inv z := by
    apply Subtype.ext
    apply j.injective
    exact (hsurj _ ((hOP z).1 z.2)).choose_spec
  right_inv p := by
    apply Subtype.ext
    exact (hsurj p p.2).choose_spec
  map_mul' a b := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

theorem equivOfEmbedding_apply (z : O) : ((equivOfEmbedding j O P hOP hsurj z : P) : E) = j z := rfl

theorem isNonunitIn_iff_of_embedding (z : L) : IsNonunitIn (O : Set L) z ↔ IsNonunitIn (P : Set E) (j z) := by
  unfold IsNonunitIn
  have h1 : z = 0 ↔ j z = 0 := ⟨fun h => by rw [h, map_zero], fun h => j.injective (by rw [h, map_zero])⟩
  have h2 : z⁻¹ ∈ O ↔ (j z)⁻¹ ∈ P := by rw [← map_inv₀]; exact hOP _
  simp only [SetLike.mem_coe]
  rw [h1, h2]

theorem map_maximalIdealOf_equivOfEmbedding : Ideal.map (equivOfEmbedding j O P hOP hsurj) (maximalIdealOf k O) = maximalIdealOf k P := by
  unfold maximalIdealOf
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show IsNonunitIn (P : Set E) ((equivOfEmbedding j O P hOP hsurj x : P) : E)
    rw [equivOfEmbedding_apply, ← isNonunitIn_iff_of_embedding j O P hOP hsurj]; exact hx
  · intro hy
    refine ⟨(equivOfEmbedding j O P hOP hsurj).symm y, ?_, by simp⟩
    show IsNonunitIn (O : Set L) (((equivOfEmbedding j O P hOP hsurj).symm y : O) : L)
    rw [isNonunitIn_iff_of_embedding j O P hOP hsurj, ← equivOfEmbedding_apply j O P hOP hsurj, RingEquiv.apply_symm_apply]; exact hy

theorem mem_maximalIdealOf_sq_iff_of_embedding (z : L) :
    z ∈ ((↑) : O → L) '' ((maximalIdealOf k O ^ 2 : Ideal O) : Set O) ↔
      j z ∈ ((↑) : P → E) '' ((maximalIdealOf k P ^ 2 : Ideal P) : Set P) := by
  have hmap : Ideal.map (equivOfEmbedding j O P hOP hsurj) (maximalIdealOf k O ^ 2) = maximalIdealOf k P ^ 2 := by
    rw [Ideal.map_pow, map_maximalIdealOf_equivOfEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨equivOfEmbedding j O P hOP hsurj a, ?_, rfl⟩
    rw [← hmap]; exact Ideal.mem_map_of_mem _ ha
  · rintro ⟨b, hb, hbz⟩
    refine ⟨(equivOfEmbedding j O P hOP hsurj).symm b, ?_, ?_⟩
    · rw [← hmap, SetLike.mem_coe, ← Ideal.comap_symm] at hb
      exact Ideal.mem_comap.mp hb
    · apply j.injective
      rw [← equivOfEmbedding_apply j O P hOP hsurj, RingEquiv.apply_symm_apply, hbz]

theorem isRegularLocalRing_of_embedding [IsRegularLocalRing P] : IsRegularLocalRing O :=
  IsRegularLocalRing.of_ringEquiv (equivOfEmbedding j O P hOP hsurj).symm

theorem isLogCanonicalAt_of_embedding (θ : L → L) (θE : E → E) (hθ : ∀ z, j (θ z) = θE (j z)) (h : IsLogCanonicalAt k P θE) :
    IsLogCanonicalAt k O θ := by
  have hit : ∀ n z, j (θ^[n] z) = θE^[n] (j z) := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hθ, ih]
  rcases h with ⟨s, hs, hns⟩ | h
  · obtain ⟨z, rfl⟩ := hsurj s hs
    left
    refine ⟨z, (hOP z).2 hs, ?_⟩
    rw [isNonunitIn_iff_of_embedding j O P hOP hsurj, hθ]; exact hns
  · right
    intro n
    obtain ⟨s, hs, hns, hsq⟩ := h n
    obtain ⟨z, rfl⟩ := hsurj s hs
    refine ⟨z, (hOP z).2 hs, (isNonunitIn_iff_of_embedding j O P hOP hsurj z).2 hns, ?_⟩
    rw [mem_maximalIdealOf_sq_iff_of_embedding j O P hOP hsurj, hit]; exact hsq

end Transfer

end Foliation.Curves.LocalToGlobal
