import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CoefficientFieldOfWeierstrassDivisor
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableAdjoinOfDense
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TranscendenceDegreeOfSeparable
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

open IntermediateField

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem dense_of_dense_of_forall_eq_div (L F0 : IntermediateField k Ω) (A : Subalgebra k L)
    (hfrac : ∀ g : L, ∃ a ∈ A, ∃ b ∈ A, g = a / b)
    (hd : ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ F0, w ((g : Ω) - f) < ε) :
    ∀ x ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ F0, w (x - f) < ε := by
  intro x hx ε hε
  obtain ⟨a, ha, b, hb, hab⟩ := hfrac ⟨x, hx⟩
  have hx' : x = (a : Ω) / (b : Ω) := by
    have := congrArg (fun z : L => (z : Ω)) hab
    simpa using this
  by_cases hb0 : (b : Ω) = 0
  · refine ⟨0, F0.zero_mem, ?_⟩
    rw [hx', hb0, div_zero, sub_zero, map_zero]
    exact hε
  have hB : 0 < w (b : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff w).2 hb0
  set C : ℝ≥0 := max (w (a : Ω)) (w (b : Ω)) + 1
  have hC : 0 < C := by positivity
  set δ : ℝ≥0 := min (w (b : Ω)) (ε * w (b : Ω) * w (b : Ω) / C) / 2
  have hpos : 0 < ε * w (b : Ω) * w (b : Ω) / C := by positivity
  have hδ0 : 0 < δ := half_pos (lt_min hB hpos)
  have hδB : δ < w (b : Ω) :=
    lt_of_lt_of_le (half_lt_self (lt_min hB hpos)) (min_le_left _ _)
  have hδC : δ * C < ε * w (b : Ω) * w (b : Ω) := by
    have h1 : δ < ε * w (b : Ω) * w (b : Ω) / C :=
      lt_of_lt_of_le (half_lt_self (lt_min hB hpos)) (min_le_right _ _)
    rwa [lt_div_iff₀ hC] at h1
  obtain ⟨f1, hf1, h1⟩ := hd a ha δ hδ0
  obtain ⟨f2, hf2, h2⟩ := hd b hb δ hδ0
  have hw2 : w f2 = w (b : Ω) := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_trans h2 hδB
  have hf20 : f2 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw2
    exact hB.ne' hw2.symm
  refine ⟨f1 / f2, F0.div_mem hf1 hf2, ?_⟩
  have e1 : x - f1 / f2 = ((a : Ω) * (f2 - b) + (b : Ω) * ((a : Ω) - f1)) / ((b : Ω) * f2) := by
    rw [hx']
    field_simp
    ring
  rw [e1, map_div₀, map_mul, hw2, div_lt_iff₀ (mul_pos hB hB)]
  refine lt_of_le_of_lt (w.map_add _ _) ?_
  rw [map_mul, map_mul, Valuation.map_sub_swap w f2]
  have hA : w (a : Ω) ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le)
  have hBC : w (b : Ω) ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le)
  refine max_lt ?_ ?_
  · calc w (a : Ω) * w ((b : Ω) - f2) ≤ C * δ := mul_le_mul' hA h2.le
      _ = δ * C := mul_comm _ _
      _ < _ := by simpa [mul_assoc] using hδC
  · calc w (b : Ω) * w ((a : Ω) - f1) ≤ C * δ := mul_le_mul' hBC h1.le
      _ = δ * C := mul_comm _ _
      _ < _ := by simpa [mul_assoc] using hδC

theorem forall_isSeparable_sup_adjoin_of_dense [Desingularization.PerfectBaseField k] (hDE : ImmediateExtensions.DerivationExtendsToSeparable k Ω w) (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (L l : IntermediateField k Ω)
    (hL : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w L)) (hT : HasBoundedDerivations k (Desingularization.restrict w L)) (hl : Algebra.EssFiniteType k l)
    (hsub : (l : Set Ω) ⊆ Desingularization.henselization w L) {W : Ω} (hW : W ∈ L)
    (hd : ∀ x ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ l ⊔ k⟮W⟯, w (x - f) < ε) :
    ∀ x ∈ L, IsSeparable (l ⊔ k⟮W⟯ : IntermediateField k Ω) x :=
  isSeparable_sup_adjoin_of_dense hDE hHenselImmediateIdempotent L l hL hT hl hsub hW hd

theorem henselization_eq_of_isSeparable_of_dense (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (L F0 l : IntermediateField k Ω) {W : Ω} (hF0 : F0 = l ⊔ k⟮W⟯)
    (hsub : (l : Set Ω) ⊆ Desingularization.henselization w L) (hW : W ∈ L) (hs : ∀ x ∈ L, IsSeparable F0 x)
    (hd : ∀ x ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ F0, w (x - f) < ε) : Desingularization.henselization w F0 = Desingularization.henselization w L := by
  obtain ⟨⟨E, hE⟩, hLE, -, -⟩ := hHenselImmediateIdempotent L
  obtain ⟨-, -, hmono0, -⟩ := hHenselImmediateIdempotent F0
  obtain ⟨-, -, hmonoL, -⟩ := hHenselImmediateIdempotent L
  apply Set.Subset.antisymm
  · apply hmonoL F0
    have hle : F0 ≤ E := by
      rw [hF0]
      refine sup_le (fun x hx => ?_) ?_
      · rw [← SetLike.mem_coe, hE]
        exact hsub hx
      · rw [adjoin_simple_le_iff, ← SetLike.mem_coe, hE]
        exact hLE hW
    intro x hx
    rw [← hE]
    exact hle hx
  · exact hmono0 L fun x hx => ⟨hs x hx, hd x hx⟩

theorem trdeg_add_one_eq_of_isSeparable (L l : IntermediateField k Ω) {n : ℕ} (ut : Fin n → Ω) {W : Ω} (hW : W ∈ L)
    (hut : ∀ i, ut i ∈ L) (htr : Algebra.trdeg k l = n)
    (halg : ∀ t ∈ l, IsAlgebraic (adjoin k (Set.range ut)) t)
    (hind : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim W ut))
    (hs : ∀ x ∈ L, IsSeparable (l ⊔ k⟮W⟯ : IntermediateField k Ω) x) :
    Algebra.trdeg k l + 1 = Algebra.trdeg k L :=
  trdeg_add_one_eq_trdeg_of_isSeparable L l ut hW hut htr halg hind hs

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
