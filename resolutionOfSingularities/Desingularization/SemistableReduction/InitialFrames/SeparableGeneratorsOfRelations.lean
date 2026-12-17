import Desingularization.SemistableReduction.InitialFrames.SeparableCompositumIndependence
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

theorem exists_separable_generators_of_linear_relations [IsAlgClosed P] (p : ℕ) [Fact p.Prime] [CharP P p] (B K' L : Subfield P)
    (hBK : B ≤ K') {m : ℕ} (y : Fin m → P) (hyL : ∀ l, y l ∈ L)
    (hyK : AlgebraicIndependent K' y) (S : Finset P) (hSL : ∀ s ∈ S, s ∈ L)
    (hS : ∀ x ∈ L, x ∈ Subfield.closure ((B : Set P) ∪ Set.range y ∪ (S : Set P)))
    (hsep : ∀ x ∈ L, ∃ f : P[X], f.Separable ∧
      (∀ i, f.coeff i ∈ Subfield.closure ((B : Set P) ∪ Set.range y)) ∧ f.eval x = 0) :
    ∃ (r : ℕ) (b : Fin r → P), (∀ s, b s ∈ K') ∧ (∀ s, IsSeparable B (b s)) ∧
      ∀ (r' : ℕ) (x : Fin r' → P), (∀ s, x s ∈ L) → ∀ c : Fin r' → P, (∀ s, c s ∈ K') →
        ∑ s, c s * x s = 0 → ∃ (e : ℕ) (a : Fin e → P) (d : Fin e → Fin r' → P),
          (∀ l, a l ∈ K') ∧ (∀ l s, d l s ∈ Subfield.closure ((B : Set P) ∪ Set.range b)) ∧
          (∀ l, ∑ s, d l s * x s = 0) ∧ ∀ s, c s = ∑ l, a l * d l s := by
  classical
  obtain ⟨E, hEfd, hEsep, hEs, hE⟩ := exists_finite_separable_linearIndependent_over_compositum p B K' L hBK y hyL hyK S hSL hS hsep
  obtain ⟨θ, -, hθsep, hθrep⟩ := exists_primitive_element_aeval B E
  have hθint : IsIntegral K' θ := by
    obtain ⟨f, hfm, hfc, hfx⟩ := exists_monic_eval_eq_zero_of_isIntegral hθsep.isIntegral
    refine isIntegral_of_monic_eval_eq_zero f hfm (fun i => ?_) hfx
    have := hfc i; rw [range_algebraMap_subfield] at this ⊢; exact hBK this
  let N := (minpoly K' θ).natDegree
  let b : Fin (N + 1) → P := fun s => ((minpoly K' θ).coeff s : P)
  refine ⟨N + 1, b, fun s => SetLike.coe_mem _, fun s => isSeparable_minpoly_coeff B K' hBK θ hθsep hθint s, ?_⟩
  let B₃ := Subfield.closure ((B : Set P) ∪ Set.range b)
  have hB₃K : B₃ ≤ K' := by
    rw [Subfield.closure_le]
    rintro z (hz | ⟨s, rfl⟩)
    · exact hBK hz
    · exact SetLike.coe_mem _
  have hcoefB₃ : ∀ i, ((minpoly K' θ).map (algebraMap K' P)).coeff i ∈ B₃ := by
    intro i
    rw [coeff_map]
    by_cases hi : i ≤ N
    · exact Subfield.subset_closure (Or.inr ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero]; exact B₃.zero_mem
  have hD1 : ∀ a ∈ E, ∃ d : Fin N → P, (∀ r, d r ∈ B₃) ∧ a = ∑ r, d r * θ ^ (r : ℕ) := by
    intro a ha
    obtain ⟨qB, hq⟩ := hθrep a ha
    obtain ⟨d, hd, hqd⟩ := exists_eval_eq_sum_pow_of_natDegree_eq B₃ ((minpoly K' θ).map (algebraMap K' P)) (qB.map (algebraMap B P))
      ((minpoly.monic hθint).map _) hcoefB₃
      (fun i => by rw [coeff_map]; exact Subfield.subset_closure (Or.inl (SetLike.coe_mem _))) θ
      (by rw [eval_map, ← aeval_def, minpoly.aeval]) N ((minpoly.monic hθint).natDegree_map _)
    refine ⟨d, hd, ?_⟩
    rw [hq, aeval_def, eval₂_eq_eval_map, hqd]
  have hD2 := eq_zero_of_sum_mul_pow_lt_minpoly_natDegree K' θ hθint
  intro r' x hxL c hcK hsum
  obtain ⟨bs, hbs_sub, hbs_span, hbs_li⟩ := exists_linearIndependent E (Set.range x)
  have hfin : bs.Finite := (Set.finite_range x).subset hbs_sub
  let fb := hfin.toFinset
  let eq : Fin fb.card ≃ bs := fb.equivFin.symm.trans (Equiv.subtypeEquivRight fun z => hfin.mem_toFinset)
  let q := fb.card
  let β : Fin q → P := fun j => ((eq j : bs) : P)
  have hβL : ∀ j, β j ∈ L := by
    intro j
    obtain ⟨s, hs⟩ := hbs_sub (eq j).2
    show ((eq j : bs) : P) ∈ L
    rw [← hs]; exact hxL s
  have hli2 : LinearIndependent E β := hbs_li.comp eq eq.injective
  have hβE : ∀ c' : Fin q → P, (∀ j, c' j ∈ E) → ∑ j, c' j * β j = 0 → ∀ j, c' j = 0 := by
    intro c' hc' h0 j
    have := Fintype.linearIndependent_iff.1 hli2 (fun j => ⟨c' j, hc' j⟩) (by
      simp only [Algebra.smul_def]; exact h0) j
    exact congrArg Subtype.val this
  have hrange : Set.range β = bs := by
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact (eq j).2
    · intro hz; obtain ⟨j, hj⟩ := eq.surjective ⟨z, hz⟩; exact ⟨j, congrArg Subtype.val hj⟩
  have hspan : ∀ s, ∃ a : Fin q → E, ∑ j, a j • β j = x s := by
    intro s
    have : x s ∈ Submodule.span E (Set.range β) := by
      rw [hrange, hbs_span]; exact Submodule.subset_span ⟨s, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun E).1 this
  choose A hA using hspan
  have hxA : ∀ s, x s = ∑ j, (A s j : P) * β j := by
    intro s; rw [← hA s]; simp only [Algebra.smul_def]; rfl
  have hcoef : ∀ j, ∑ s, c s * (A s j : P) = 0 := by
    refine hE β hβL hβE (fun j => ∑ s, c s * (A s j : P)) (fun j => ?_) ?_
    · refine Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ ?_ ?_
      · exact Subfield.subset_closure (Or.inr (hcK s))
      · exact Subfield.subset_closure (Or.inl (mem_algebraicClosure_iff.2
          (mem_separableClosure_iff.1 (hEs (A s j).2)).isIntegral.isAlgebraic))
    · rw [← hsum]
      simp_rw [hxA, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  choose dd hddB hdd using fun s j => hD1 (A s j) (A s j).2
  have hsys : ∀ j (r : Fin N), ∑ s, dd s j r * c s = 0 := by
    intro j
    have := hD2 (fun r => ∑ s, c s * dd s j r) (fun r => ?_) ?_
    · intro r; rw [← this r]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rw [range_algebraMap_subfield]
      exact Subfield.sum_mem _ fun s _ => Subfield.mul_mem _ (hcK s) (hB₃K (hddB s j r))
    · rw [← hcoef j]
      simp_rw [hdd, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨e, a', d', ha'K, hd'B, hd'rel, hca⟩ := exists_sum_mul_solutions_of_coeff_mem B₃ K' hB₃K
    (fun (jr : Fin q × Fin N) s => dd s jr.1 jr.2) (fun jr s => hddB s jr.1 jr.2) c hcK
    (fun jr => hsys jr.1 jr.2)
  refine ⟨e, a', d', ha'K, hd'B, fun l => ?_, hca⟩
  have h1 : ∀ j, ∑ s, d' l s * (A s j : P) = 0 := by
    intro j
    have h2 : ∑ s, d' l s * (A s j : P) = ∑ r : Fin N, (∑ s, dd s j r * d' l s) * θ ^ (r : ℕ) := by
      simp_rw [hdd, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    exact Finset.sum_eq_zero fun r _ => by rw [hd'rel l (j, r), zero_mul]
  calc ∑ s, d' l s * x s = ∑ j, (∑ s, d' l s * (A s j : P)) * β j := by
        simp_rw [hxA, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h1 j, zero_mul]

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
