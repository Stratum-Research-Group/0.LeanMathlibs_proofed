import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicTransitivity
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicClosureApproximation
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem algebraicClosure_algebraicClosure_eq (L E : IntermediateField k Ω) (hLE : L ≤ E) {θ : ℝ≥0} (hθ : θ < 1)
    (hstep : ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ * w g) : ∀ g ∈ E, MemAlgebraicClosure w L g := by
  have hn : ∀ n : ℕ, ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ ^ n * w g := by
    intro n
    induction n with
    | zero => intro g _; exact ⟨0, L.zero_mem, by simp⟩
    | succ n ih =>
      intro g hg
      obtain ⟨a₁, ha₁, h₁⟩ := hstep g hg
      obtain ⟨a₂, ha₂, h₂⟩ := ih (g - a₁) (E.sub_mem hg (hLE ha₁))
      refine ⟨a₁ + a₂, L.add_mem ha₁ ha₂, ?_⟩
      rw [show g - (a₁ + a₂) = g - a₁ - a₂ by ring]
      calc w (g - a₁ - a₂) ≤ θ ^ n * w (g - a₁) := h₂
        _ ≤ θ ^ n * (θ * w g) := by gcongr
        _ = θ ^ (n + 1) * w g := by ring
  intro g hg ε hε
  rcases eq_or_ne (w g) 0 with h0 | h0
  · exact ⟨0, L.zero_mem, by rw [sub_zero, h0]; exact hε⟩
  have hpos : 0 < w g := pos_iff_ne_zero.2 h0
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / w g from div_pos hε hpos) hθ
  obtain ⟨a, ha, h⟩ := hn n g hg
  refine ⟨a, ha, h.trans_lt ?_⟩
  calc θ ^ n * w g < ε / w g * w g := mul_lt_mul_of_pos_right hn' hpos
    _ = ε := div_mul_cancel₀ _ h0

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf]

theorem mem_of_isAlgebraic {x : Ω} (h : IsAlgebraic Cf x) : x ∈ Cf := by
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one Cf x
    (IsAlgClosed.degree_eq_one_of_irreducible Cf (minpoly.irreducible h.isIntegral))
  rw [← hy]; exact y.2

theorem isIntegral_exchange {T T' : Ω} (hT' : T' ∉ Cf)
    (h : IsIntegral (Cf ⊔ k⟮T⟯ : IntermediateField k Ω) T') :
    IsIntegral (Cf ⊔ k⟮T'⟯ : IntermediateField k Ω) T := by
  rw [← restrictScalars_adjoin_eq_sup] at h ⊢
  have h1 : IsIntegral Cf⟮T⟯ T' := h
  have h2 : IsAlgebraic (Algebra.adjoin Cf {T}) T' :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 h1.isAlgebraic
  have hbot : ∀ x : Ω, IsAlgebraic (Algebra.adjoin Cf (∅ : Set Ω)) x → x ∈ Cf := by
    intro x hx
    rw [Algebra.adjoin_empty] at hx
    exact mem_of_isAlgebraic Cf (Subalgebra.isAlgebraic_of_isAlgebraic_bot hx)
  have hex := (AlgebraicIndependent.matroid Cf Ω).closure_exchange (X := ∅) (e := T') (f := T) (by
    rw [AlgebraicIndependent.matroid_closure_eq, AlgebraicIndependent.matroid_closure_eq,
      LawfulSingleton.insert_empty_eq]
    refine ⟨(Subalgebra.mem_algebraicClosure _ _).2 h2, fun hm => hT' (hbot T' ?_)⟩
    exact (Subalgebra.mem_algebraicClosure _ _).1 hm)
  rw [AlgebraicIndependent.matroid_closure_eq, LawfulSingleton.insert_empty_eq] at hex
  have h3 : IsAlgebraic (Algebra.adjoin Cf {T'}) T := (Subalgebra.mem_algebraicClosure _ _).1 hex.1
  have h4 : IsIntegral Cf⟮T'⟯ T := ((IntermediateField.isAlgebraic_adjoin_iff).2 h3).isIntegral
  exact h4

end

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicClosureApproximation
