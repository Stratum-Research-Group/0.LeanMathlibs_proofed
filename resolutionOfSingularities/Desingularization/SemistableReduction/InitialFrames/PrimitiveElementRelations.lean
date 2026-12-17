import Desingularization.SemistableReduction.InitialFrames.LinearIndependenceOverCompositum
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

theorem eq_zero_of_sum_mul_pow_lt_minpoly_natDegree (F : Type*) [Field F] [Algebra F P] (t : P) (ht : IsIntegral F t) :
    ∀ c : Fin (minpoly F t).natDegree → P, (∀ r, c r ∈ Set.range (algebraMap F P)) →
      ∑ r, c r * t ^ (r : ℕ) = 0 → ∀ r, c r = 0 := by
  intro c hc h0
  choose c' hc' using hc
  let f : F[X] := ∑ r : Fin (minpoly F t).natDegree, C (c' r) * X ^ (r : ℕ)
  have hf : aeval t f = 0 := by
    simp only [f, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rw [← h0]; exact Finset.sum_congr rfl fun r _ => by rw [hc' r]
  have hf0 : f = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero F t hne hf
    have h2 : f.degree < (minpoly F t).natDegree := degree_sum_fin_lt _
    rw [degree_eq_natDegree (minpoly.ne_zero ht)] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  intro r
  have h3 : f.coeff r = c' r := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  rw [hf0, coeff_zero] at h3
  rw [← hc' r, ← h3, map_zero]

theorem exists_primitive_element_aeval (F : Type*) [Field F] [Algebra F P] (M : IntermediateField F P)
    [FiniteDimensional F M] [Algebra.IsSeparable F M] :
    ∃ θ : P, θ ∈ M ∧ IsSeparable F θ ∧ ∀ a ∈ M, ∃ q : F[X], a = aeval θ q := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F M
  refine ⟨α, α.2, IsSeparable.map M.val Subtype.val_injective
    (Algebra.IsSeparable.isSeparable F α), ?_⟩
  intro a ha
  have hmem : (⟨a, ha⟩ : M) ∈ IntermediateField.adjoin F {α} := hα ▸ IntermediateField.mem_top
  have halg : IsAlgebraic F α := Algebra.IsAlgebraic.isAlgebraic α
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, ?_⟩
  have h1 : M.val (aeval α q) = a := congrArg M.val hq
  rw [← h1, ← Polynomial.aeval_algHom_apply]; rfl

theorem isSeparable_minpoly_coeff [IsAlgClosed P] (B K' : Subfield P) (hBK : B ≤ K') (θ : P)
    (hθ : IsSeparable B θ) (hi : IsIntegral K' θ) :
    ∀ s, IsSeparable B ((minpoly K' θ).coeff s : P) := by
  classical
  let g := minpoly K' θ
  let gP := g.map (algebraMap K' P)
  obtain ⟨fP, -, hfs, hfc, hfθ⟩ := exists_monic_separable_eval_eq_zero_of_isSeparable hθ
  have hfK : ∀ i, fP.coeff i ∈ Set.range (algebraMap K' P) := by
    intro i; rw [range_algebraMap_subfield]; have := hfc i; rw [range_algebraMap_subfield] at this; exact hBK this
  obtain ⟨fK, hfK'⟩ := exists_map_eq_of_coeff_mem_range fP hfK
  have hdvd : g ∣ fK := minpoly.dvd K' θ (by rw [aeval_def, eval₂_eq_eval_map, hfK', hfθ])
  have hdvdP : gP ∣ fP := by rw [← hfK']; exact Polynomial.map_dvd _ hdvd
  have hroots : ∀ ρ ∈ gP.roots, ρ ∈ separableClosure B P := by
    intro ρ hρ
    rw [mem_separableClosure_iff]
    have h1 : gP.eval ρ = 0 := (mem_roots'.1 hρ).2
    obtain ⟨k, hk⟩ := hdvdP
    exact isSeparable_of_separable_eval_eq_zero fP hfs hfc (by rw [hk, eval_mul, h1, zero_mul])
  have hmon : gP.Monic := (minpoly.monic hi).map _
  have hsplit : gP = (gP.roots.map fun x => X - C x).prod :=
    (IsAlgClosed.splits gP).eq_prod_roots_of_monic hmon
  have hlift : gP ∈ lifts (algebraMap (separableClosure B P) P) := by
    rw [hsplit]
    refine Subsemiring.multiset_prod_mem _ _ fun f hf => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hf
    exact ⟨X - C ⟨ρ, hroots ρ hρ⟩, by simp⟩
  intro s
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts gP).1 hlift s
  have : ((minpoly K' θ).coeff s : P) = gP.coeff s := by rw [coeff_map]; rfl
  rw [this, ← hc]
  exact mem_separableClosure_iff.1 c.2

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
