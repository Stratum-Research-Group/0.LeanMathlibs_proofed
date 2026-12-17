import Desingularization.SemistableReduction.LevelSubgroups.QuotientByXPow
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

theorem mem_subalgebraSeriesInXPow_of_isAdditiveSeries {M : ℕ} {a : E⟦X⟧} (ha : IsAdditiveSeries p a) (h0 : ∀ e < M, coeff (p ^ e) a = 0) :
    a ∈ subalgebraSeriesInXPow (E := E) p M := by
  intro k hk
  obtain ⟨e, rfl⟩ := ha k hk
  by_cases he : e < M
  · exact absurd (h0 e he) hk
  · exact pow_dvd_pow p (by omega)

theorem exists_complement_mod_subalgebraSeriesInXPow {N : ℕ} (ψ : Fin N → E⟦X⟧) (hψ : ∀ i, IsAdditiveSeries p (ψ i)) (M : ℕ) :
    ∃ (r : ℕ) (β : Fin r → E⟦X⟧) (ex : Fin r → ℕ), (∀ j, β j ∈ additiveElements (E := E) p ψ) ∧
      Function.Injective ex ∧ (∀ j, ex j < M) ∧ (∀ j, coeff (p ^ ex j) (β j) ≠ 0) ∧
      (∀ j n, n < p ^ ex j → coeff n (β j) = 0) ∧
      additiveElements (E := E) p ψ ≤ (additiveElements p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M)) ⊔ span E (Set.range β) := by
  classical
  let good : ℕ → Prop := fun e => ∃ a ∈ additiveElements (E := E) p ψ, (∀ e' < e, coeff (p ^ e') a = 0) ∧ coeff (p ^ e) a ≠ 0
  let O := (Finset.range M).filter good
  have hb : ∀ e : O, good e.1 := fun e => (Finset.mem_filter.1 e.2).2
  choose b hbA hb0 hb1 using hb
  let eqv := O.equivFin
  refine ⟨O.card, fun j => b (eqv.symm j), fun j => (eqv.symm j).1, fun j => hbA _, ?_, ?_, fun j => hb1 _, ?_, ?_⟩
  · intro i j h
    exact eqv.symm.injective (Subtype.ext h)
  · intro j; exact Finset.mem_range.1 (Finset.mem_filter.1 (eqv.symm j).2).1
  · intro j n hn
    by_contra hc
    obtain ⟨e', rfl⟩ := isAdditiveSeries_of_mem_additiveElements p ψ hψ (hbA _) n hc
    have : e' < (eqv.symm j).1 := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).1 hn
    exact hc (hb0 _ e' this)
  · suffices H : ∀ d t, M - t = d → ∀ a ∈ additiveElements (E := E) p ψ, (∀ e' < t, coeff (p ^ e') a = 0) →
        a ∈ (additiveElements p ψ ⊓ Subalgebra.toSubmodule (subalgebraSeriesInXPow (E := E) p M)) ⊔ span E (Set.range fun j => b (eqv.symm j)) by
      intro a ha
      exact H _ 0 rfl a ha (fun e' h => absurd h (Nat.not_lt_zero _))
    intro d
    induction d with
    | zero =>
      intro t ht a ha h0
      refine mem_sup_left (mem_inf.2 ⟨ha, mem_subalgebraSeriesInXPow_of_isAdditiveSeries p (isAdditiveSeries_of_mem_additiveElements p ψ hψ ha) fun e he => h0 e (by omega)⟩)
    | succ d ih =>
      intro t ht a ha h0
      by_cases hc : coeff (p ^ t) a = 0
      · exact ih (t + 1) (by omega) a ha (fun e' he' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with h | h
          · exact h0 e' h
          · rw [h]; exact hc)
      · have htO : t ∈ O := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), a, ha, h0, hc⟩
        set j := eqv ⟨t, htO⟩
        have hj : eqv.symm j = ⟨t, htO⟩ := eqv.symm_apply_apply _
        set c := coeff (p ^ t) a / coeff (p ^ t) (b (eqv.symm j))
        have hbt : coeff (p ^ t) (b (eqv.symm j)) ≠ 0 := by rw [hj]; exact hb1 _
        have hA' : a - c • b (eqv.symm j) ∈ additiveElements (E := E) p ψ := sub_mem ha (smul_mem _ _ (hbA _))
        have h0' : ∀ e' < t + 1, coeff (p ^ e') (a - c • b (eqv.symm j)) = 0 := by
          intro e' he'
          rw [map_sub, map_smul, smul_eq_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with h | h
          · rw [h0 e' h]
            have : coeff (p ^ e') (b (eqv.symm j)) = 0 := by rw [hj]; exact hb0 _ e' h
            rw [this, mul_zero, sub_zero]
          · rw [h]
            simp only [c]
            rw [div_mul_cancel₀ _ hbt, sub_self]
        have := ih (t + 1) (by omega) _ hA' h0'
        have heq : a = (a - c • b (eqv.symm j)) + c • b (eqv.symm j) := by abel
        rw [heq]
        exact add_mem this (mem_sup_right (smul_mem _ _ (subset_span ⟨j, rfl⟩)))

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
