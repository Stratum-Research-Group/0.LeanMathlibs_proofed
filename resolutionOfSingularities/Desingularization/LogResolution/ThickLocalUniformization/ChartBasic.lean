import Desingularization.LogResolution.ThickLocalUniformization.CenterSubalgebra
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace Chart
variable {K K' : IntermediateField k Ω} (C : Chart w K) {A A' : Subalgebra k Ω} {f g : Ω}

theorem exists_isAffineModel : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ C.R = centerSubalgebra w B := by
  obtain ⟨κ, B, hB, h⟩ := C.aff
  exact ⟨κ, B, hB, SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B).symm)⟩

theorem valuation_le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact valuation_le_one_of_mem_centerSubalgebra hB.2.1 f hf

theorem mem_field_of_mem_ring (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact centerSubalgebra_le_field (fun g hg => (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩) hf

theorem inv_mem (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, -, h⟩ := C.exists_isAffineModel
  rw [h] at hf ⊢
  exact inv_mem_centerSubalgebra hf h1

theorem exists_eq_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩

private lemma isNoetherianRing_subringClosure_range_union (A : Type u) [Field A] (ψ : A →+* Ω) (s : Finset Ω) :
    IsNoetherianRing (Subring.closure (Set.range ψ ∪ (s : Set Ω))) := by
  letI := ψ.toAlgebra
  have h : Subring.closure (Set.range ψ ∪ (s : Set Ω)) = (Algebra.adjoin A (s : Set Ω)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure]; rfl
  rw [h]
  have : Algebra.FiniteType A (Algebra.adjoin A (s : Set Ω)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  exact Algebra.FiniteType.isNoetherianRing A (Algebra.adjoin A (s : Set Ω))

theorem isNoetherianRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : IsNoetherianRing C.R := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨hκB, -, S, hS⟩ := hB.1
  have hcl : B.toSubring = Subring.closure (Set.range κ.subtype ∪ (S : Set Ω)) := by
    apply le_antisymm
    · rw [hS, Algebra.adjoin_eq_ring_closure]
      apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx | hx)
      · exact Subring.subset_closure (Or.inl ⟨⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inr hx)
    · apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx)
      · exact Subalgebra.mem_toSubring.2 (hκB c c.2)
      · show x ∈ B
        rw [hS]
        exact Algebra.subset_adjoin (Or.inr hx)
  have : IsNoetherianRing B := by
    have h := isNoetherianRing_subringClosure_range_union (↥κ) κ.subtype S
    rw [← hcl] at h
    exact h
  letI : Algebra B C.R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M C.R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by intro h; rw [h] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, C.inv_mem (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · have hz : (z : Ω) ∈ centerSubalgebra w B := by rw [← hR]; exact z.2
      obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
      have h0 : h ≠ 0 := by intro h'; rw [h'] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B C.R x : C.R) : Ω) = algebraMap B C.R y := congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  exact IsLocalization.isNoetherianRing M C.R inferInstance

theorem monomialParams_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem coordinates_mem (i : C.CoordinateIndex) : C.coordinates i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem params_mem_and_valuation_lt_one (i : Fin C.r ⊕ Fin C.c) : C.params i ∈ C.R ∧ w (C.params i) < 1 := by
  rcases i with i | i
  · exact C.x_mem i
  · exact C.y_mem i

theorem memIdealSpan_params (hf : f ∈ C.R) (h1 : w f < 1) : MemIdealSpan C.R C.params f := by
  show MemIdealSpan C.R (Sum.elim C.x C.y) f
  exact memIdealSpan_sumElim_iff.2 (C.max_eq f hf h1)

end Chart

end Desingularization.LogResolution.ValuationCenters
