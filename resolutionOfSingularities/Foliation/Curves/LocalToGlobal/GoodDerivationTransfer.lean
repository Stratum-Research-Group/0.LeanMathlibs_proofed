import Foliation.Curves.LocalToGlobal.EssentiallyEtaleOverIntersection
import Foliation.Curves.LocalToGlobal.GoodDerivationEtale
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem iterate_resDer_coe (A : Subalgebra k E) (D : Derivation k E E) (h : ∀ x ∈ A, D x ∈ A) (n : ℕ) (z : A) :
    (((⇑(restrictDerivationToSubalgebra A D h))^[n] z : A) : E) = (⇑D)^[n] (z : E) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem isLogCanonicalAt_of_isGood_resDer (O : Subalgebra k E) [IsLocalRing O] (D : Derivation k E E) (h : ∀ x ∈ O, D x ∈ O)
    (hg : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra O D h)) : Statement.CompleteModels.IsLogCanonicalAt k O D := by
  classical
  have hnu : ∀ a : O, Statement.CompleteModels.IsNonunitIn (O : Set E) (a : E) ↔ a ∈ maximalIdeal O := by
    intro a
    rw [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro (h0 | hi) ⟨u, hu⟩
      · have : (a : E) ≠ 0 := by
          intro h'; have := congrArg Subtype.val u.mul_inv; rw [hu] at this
          simp [h'] at this
        exact this h0
      · apply hi
        have h1 : (a : E) * ((u⁻¹ : Oˣ) : O) = 1 := by rw [← hu]; exact congrArg Subtype.val u.mul_inv
        rw [← eq_inv_of_mul_eq_one_right h1]; exact Subtype.mem _
    · intro hna
      by_cases h0 : (a : E) = 0
      · exact Or.inl h0
      · right; intro hi
        exact hna ⟨⟨a, ⟨(a : E)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  have hmax : Statement.CompleteModels.maximalIdealOf k O = maximalIdeal O := by
    unfold Statement.CompleteModels.maximalIdealOf
    have : {x : O | Statement.CompleteModels.IsNonunitIn (O : Set E) (x : E)} = (maximalIdeal O : Set O) := by
      ext a; exact hnu a
    rw [this, Ideal.span_eq]
  rcases hg with ⟨s, hs⟩ | hn
  · left
    refine ⟨s, s.2, fun h' => hs ((hnu _).1 h')⟩
  · right
    intro n
    obtain ⟨z, hz, hzn⟩ := hn n
    refine ⟨z, z.2, (hnu z).2 hz, ?_⟩
    rintro ⟨w, hw, hwe⟩
    apply hzn
    rw [hmax] at hw
    have : (⇑(restrictDerivationToSubalgebra O D h))^[n] z = w := Subtype.ext (by rw [iterate_resDer_coe, hwe])
    rw [this]; exact hw

end Foliation.Curves.LocalToGlobal
