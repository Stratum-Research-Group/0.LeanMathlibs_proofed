import Desingularization.SemistableReduction.GoodOpenLoci.InfiniteIndexEvalValuation
import Desingularization.SemistableReduction.GoodOpenLoci.FiniteIndexOfEvalSubValuation
import Desingularization.SemistableReduction.GoodOpenLoci.JetCosetSeparation

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

private lemma valuation_aeval_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {Q : Fin 2 → Ω}
    (hQ : ∀ i, w (Q i) ≤ 1) (g : MvPolynomial (Fin 2) k) : w (aeval Q g) ≤ 1 := by
  rw [aeval_def, ← MvPolynomial.eval_map]
  exact valuation_eval_le_one w (hasIntegralCoeffs_map_algebraMap w hw g) hQ

private lemma valuation_aeval_coord_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {Q : Fin 2 → Ω}
    (hQ : ∀ i, w (Q i) ≤ 1) (j : Fin 2) (f : Polynomial k) :
    w (Polynomial.aeval (Q j) f) ≤ 1 := by
  have e := Polynomial.aeval_algHom_apply
    (MvPolynomial.aeval Q : MvPolynomial (Fin 2) k →ₐ[k] Ω) (X j) f
  rw [aeval_X] at e
  rw [e]
  exact valuation_aeval_le_one w hw hQ _

private lemma exists_coord_transcendental_of_not_forall_algebraic (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    {Q : Fin 2 → Ω} (hQ : ∀ i, w (Q i) ≤ 1)
    (h : ¬ ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (Q i) f) < 1) :
    ∃ j, ∀ f : Polynomial k, f ≠ 0 → w (Polynomial.aeval (Q j) f) = 1 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun f hf => le_antisymm (valuation_aeval_coord_le_one w hw hQ j f) (hj f hf)⟩

private lemma forall_valuation_le_one_of_near {P₀ Q : Fin 2 → Ω} (hP₀ : ∀ i, w (P₀ i) ≤ 1)
    (h0 : w (Q 0 - P₀ 0) < 1) (h1 : w (Q 1 - P₀ 1) < 1) : ∀ i, w (Q i) ≤ 1 := by
  intro i
  have e : Q i = (Q i - P₀ i) + P₀ i := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ?_ (hP₀ i))
  fin_cases i
  · exact h0.le
  · exact h1.le

private lemma le_valuation_aeval_sub_of_near_branch (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {P₀ Q : Fin 2 → Ω}
    (hP₀ : ∀ i, w (P₀ i) ≤ 1) (h : MvPolynomial (Fin 2) k)
    (hd0 : w (aeval P₀ (pderiv 0 h) - 1) < 1) (hd1 : w (aeval P₀ (pderiv 1 h)) < 1)
    (h0 : w (Q 0 - P₀ 0) < 1) (h1 : w (Q 1 - P₀ 1) < 1)
    (hbr : w (Q 1 - P₀ 1) ≤ w (Q 0 - P₀ 0)) (hpos : 0 < w (Q 0 - P₀ 0)) :
    w (Q 0 - P₀ 0) ≤ w (aeval Q h - aeval P₀ h) := by
  have hQ := forall_valuation_le_one_of_near w hP₀ h0 h1
  have ht := valuation_taylor_remainder_le_sq w (hasIntegralCoeffs_map_algebraMap w hw h) hP₀ hQ
  rw [pderiv_map, pderiv_map] at ht
  simp only [MvPolynomial.eval_map, ← aeval_def] at ht
  rw [max_eq_left hbr] at ht
  set a := aeval P₀ (pderiv 0 h)
  set b := aeval P₀ (pderiv 1 h)
  have hsq : w (Q 0 - P₀ 0) ^ 2 < w (Q 0 - P₀ 0) := by
    rw [sq]
    calc w (Q 0 - P₀ 0) * w (Q 0 - P₀ 0) < w (Q 0 - P₀ 0) * 1 := mul_lt_mul_of_pos_left h0 hpos
      _ = _ := mul_one _
  have ha : w a = 1 := by
    have e : a = 1 + (a - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hd0), map_one]
  have hb : w (b * (Q 1 - P₀ 1)) < w (Q 0 - P₀ 0) := by
    rw [map_mul]
    calc w b * w (Q 1 - P₀ 1) ≤ w b * w (Q 0 - P₀ 0) := mul_le_mul' le_rfl hbr
      _ < 1 * w (Q 0 - P₀ 0) := mul_lt_mul_of_pos_right hd1 hpos
      _ = w (Q 0 - P₀ 0) := one_mul _
  by_contra hlt
  push Not at hlt
  have e : a * (Q 0 - P₀ 0) = (aeval Q h - aeval P₀ h) - b * (Q 1 - P₀ 1) -
      (aeval Q h - aeval P₀ h - (a * (Q 0 - P₀ 0) + b * (Q 1 - P₀ 1))) := by ring
  have hlt2 : w (a * (Q 0 - P₀ 0)) < w (Q 0 - P₀ 0) := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hb)) (lt_of_le_of_lt ht hsq))
  rw [map_mul, ha, one_mul] at hlt2
  exact lt_irrefl _ hlt2

private lemma exists_separating_of_coset_or_not_finiteIndex {S : Finset (Fin 2 → Ω)} {P₀ : Fin 2 → Ω} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (h₀ : MvPolynomial (Fin 2) k) (I : Ideal (MvPolynomial (Fin 2) k))
    (key : ∀ Q ∈ S, Q ≠ P₀ → (∀ h, h - h₀ ∈ I → ρ ≤ w (aeval Q h - aeval P₀ h)) ∨
      ¬ ((evalSubValuationLt (k := k) w Q P₀ ρ hρ).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex) :
    ∃ q : MvPolynomial (Fin 2) k, ∀ Q ∈ S, Q ≠ P₀ → ρ ≤ w (aeval Q q - aeval P₀ q) := by
  classical
  obtain ⟨x, hxI, hx⟩ := exists_mem_add_not_mem_of_not_finiteIndex (Submodule.toAddSubgroup I) h₀
    (S.filter (fun Q => Q ≠ P₀ ∧ ¬ ∀ h, h - h₀ ∈ I → ρ ≤ w (aeval Q h - aeval P₀ h)))
    (fun Q => evalSubValuationLt (k := k) w Q P₀ ρ hρ)
    (fun Q hQ => by
      rw [Finset.mem_filter] at hQ
      exact (key Q hQ.1 hQ.2.1).resolve_left hQ.2.2)
  refine ⟨h₀ + x, fun Q hQ hne => ?_⟩
  by_cases hs : ∀ h, h - h₀ ∈ I → ρ ≤ w (aeval Q h - aeval P₀ h)
  · exact hs _ (by simpa using hxI)
  · have h2 : ¬ w (aeval Q (h₀ + x) - aeval P₀ (h₀ + x)) < ρ :=
      hx Q (Finset.mem_filter.2 ⟨hQ, hne, hs⟩)
    exact not_lt.1 h2

theorem exists_mvPolynomial_separating_points [Finite k] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (P₀ : Fin 2 → Ω) (S : Finset (Fin 2 → Ω)) (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hP₀ : ∀ i, w (P₀ i) ≤ 1)
    (hfar : ∀ Q ∈ S, Q ≠ P₀ → ρ ≤ w (Q 0 - P₀ 0) ∨ ρ ≤ w (Q 1 - P₀ 1))
    (hbr : ∀ Q ∈ S, w (Q 0 - P₀ 0) < 1 → w (Q 1 - P₀ 1) < 1 → w (Q 1 - P₀ 1) ≤ w (Q 0 - P₀ 0)) :
    ∃ q : MvPolynomial (Fin 2) k, ∀ Q ∈ S, Q ≠ P₀ → ρ ≤ w (aeval Q q - aeval P₀ q) := by
  classical
  rcases eq_zero_or_pos ρ with hρ0 | hρpos
  · subst hρ0
    exact ⟨0, fun Q _ _ => zero_le⟩
  have hnearρ : ∀ Q ∈ S, Q ≠ P₀ → w (Q 0 - P₀ 0) < 1 → w (Q 1 - P₀ 1) < 1 →
      ρ ≤ w (Q 0 - P₀ 0) := by
    intro Q hQ hne h0 h1
    rcases hfar Q hQ hne with h | h
    · exact h
    · exact h.trans (hbr Q hQ h0 h1)
  have hfar1 : ∀ Q : Fin 2 → Ω, ¬ (w (Q 0 - P₀ 0) < 1 ∧ w (Q 1 - P₀ 1) < 1) →
      1 ≤ w (Q 0 - P₀ 0) ∨ 1 ≤ w (Q 1 - P₀ 1) := by
    intro Q hn
    by_contra hc
    push Not at hc
    exact hn hc
  by_cases halg : ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (P₀ i) f) < 1
  · obtain ⟨h₀, I, hfI, hIlow, hcoset⟩ := exists_jet_coset_separating_points w hw P₀ hP₀ halg
      (S.filter (fun Q => (∀ i, w (Q i) ≤ 1) ∧
        (∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (Q i) f) < 1) ∧
        ¬ (∀ g : MvPolynomial (Fin 2) k, w (aeval P₀ g) < 1 → w (aeval Q g) < 1)))
      (fun Q hQ => (Finset.mem_filter.1 hQ).2)
    refine exists_separating_of_coset_or_not_finiteIndex w hρpos h₀ I (fun Q hQS hne => ?_)
    by_cases hbig : ∃ j, 1 < w (Q j)
    · right
      obtain ⟨j, hj⟩ := hbig
      obtain ⟨f, hf0, hf⟩ := hfI j
      exact not_finiteIndex_evalSubValuationLt_of_one_lt w hw P₀ Q hP₀ j hj I f hf0 hf ρ hρpos hρ
    push Not at hbig
    by_cases hn : w (Q 0 - P₀ 0) < 1 ∧ w (Q 1 - P₀ 1) < 1
    · left
      intro h hh
      have hr := hnearρ Q hQS hne hn.1 hn.2
      exact hr.trans (le_valuation_aeval_sub_of_near_branch w hw hP₀ h (hcoset h hh).1.1 (hcoset h hh).1.2 hn.1 hn.2
        (hbr Q hQS hn.1 hn.2) (lt_of_lt_of_le hρpos hr))
    have hf1 := hfar1 Q hn
    by_cases hsub : ∀ g : MvPolynomial (Fin 2) k, w (aeval P₀ g) < 1 → w (aeval Q g) < 1
    · left
      intro h hh
      exact hρ.trans ((hcoset h hh).2.2 Q hbig hf1 hsub)
    by_cases hQa : ∀ i, ∃ f : Polynomial k, f ≠ 0 ∧ w (Polynomial.aeval (Q i) f) < 1
    · left
      intro h hh
      exact hρ.trans ((hcoset h hh).2.1 Q (Finset.mem_filter.2 ⟨hQS, hbig, hQa, hsub⟩))
    · right
      obtain ⟨j, htr⟩ := exists_coord_transcendental_of_not_forall_algebraic w hw hbig hQa
      obtain ⟨f, hf0, hf⟩ := hfI j
      intro hfi
      apply not_finiteIndex_evalValuationLtOne_of_transcendental w hw Q j htr I f hf0 hf
      have := hfi
      refine AddSubgroup.finiteIndex_of_le
        (H := (evalSubValuationLt (k := k) w Q P₀ ρ hρpos).addSubgroupOf (Submodule.toAddSubgroup I)) ?_
      intro d hd
      rw [AddSubgroup.mem_addSubgroupOf] at hd ⊢
      have hdI : (d : MvPolynomial (Fin 2) k) ∈ I := d.2
      have hP := hIlow _ hdI
      change w (aeval Q (d : MvPolynomial (Fin 2) k) - aeval P₀ (d : MvPolynomial (Fin 2) k)) < ρ
        at hd
      change w (aeval Q (d : MvPolynomial (Fin 2) k)) < 1
      have e : aeval Q (d : MvPolynomial (Fin 2) k) =
          (aeval Q (d : MvPolynomial (Fin 2) k) - aeval P₀ (d : MvPolynomial (Fin 2) k)) +
            aeval P₀ (d : MvPolynomial (Fin 2) k) := by ring
      rw [e]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_lt_of_le hd hρ) hP)
  · obtain ⟨j, htr⟩ := exists_coord_transcendental_of_not_forall_algebraic w hw hP₀ halg
    have h1I : ∀ i, Polynomial.aeval (X i : MvPolynomial (Fin 2) k) (1 : Polynomial k) ∈
        (⊤ : Ideal (MvPolynomial (Fin 2) k)) := fun _ => Submodule.mem_top
    have hlow : ¬ ((evalValuationLtOne (k := k) w P₀).addSubgroupOf
        (Submodule.toAddSubgroup (⊤ : Ideal (MvPolynomial (Fin 2) k)))).FiniteIndex :=
      not_finiteIndex_evalValuationLtOne_of_transcendental w hw P₀ j htr ⊤ 1 one_ne_zero (h1I j)
    refine exists_separating_of_coset_or_not_finiteIndex w hρpos 0 ⊤ (fun Q hQS hne => Or.inr ?_)
    by_cases hbig : ∃ i, 1 < w (Q i)
    · obtain ⟨i, hi⟩ := hbig
      exact not_finiteIndex_evalSubValuationLt_of_one_lt w hw P₀ Q hP₀ i hi ⊤ 1 one_ne_zero (h1I i) ρ hρpos hρ
    push Not at hbig
    by_cases hn : w (Q 0 - P₀ 0) < 1 ∧ w (Q 1 - P₀ 1) < 1
    · exact not_finiteIndex_evalSubValuationLt_of_branch w hw P₀ Q hP₀ j htr hn.1 hn.2 (hbr Q hQS hn.1 hn.2) ρ hρpos
        (hnearρ Q hQS hne hn.1 hn.2) ⊤ 1 one_ne_zero (h1I j)
    have hle : evalSubValuationLt (k := k) w Q P₀ ρ hρpos ≤ evalSubValuationLt (k := k) w Q P₀ 1 one_pos := by
      intro q hq
      change w (aeval Q q - aeval P₀ q) < ρ at hq
      change w (aeval Q q - aeval P₀ q) < 1
      exact lt_of_lt_of_le hq hρ
    exact not_finiteIndex_of_le hle
      (fun h1 => hlow (finiteIndex_evalValuationLtOne_of_evalSubValuationLt w hw P₀ Q hP₀ hbig (hfar1 Q hn) ⊤ h1))

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation
