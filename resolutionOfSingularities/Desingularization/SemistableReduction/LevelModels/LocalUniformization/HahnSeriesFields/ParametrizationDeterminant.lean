import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PolynomialParametrization
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
  {G : Type*} [Group G] {e : ℕ}

lemma characterDegree_C (c : Fin e → κ) : characterDegree (fun l => C (c l)) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun l _ => by simp)

theorem det_coeff_ne_zero_of_isPolynomialParametrization {Θa Θb : (Fin e → κ) → G} (ha : IsAdditive Θa) (hb : IsAdditive Θb)
    (nb : NoPolynomialLineInKernel p Θb) {fa fb : Fin e → κ → G}
    (sa : ∀ i s, Θa (Pi.single i s) = fa i s) (sb : ∀ l s, Θb (Pi.single l s) = fb l s)
    {P P' : Fin e → κ[X]} {Q Q' : Fin e → Fin e → κ[X]}
    (h1 : ∀ i, IsPolynomialParametrization p (fa i) Θb (P i) (Q i)) (h2 : ∀ l, IsPolynomialParametrization p (fb l) Θa (P' l) (Q' l))
    (d1 : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (d2 : ∀ l i, (Q' l i).natDegree ≤ (P' l).natDegree) :
    (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, c0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 c0
  change c l₀ ≠ 0 at hl₀
  obtain ⟨u, R, -, -, u0, hR⟩ := right_ore_condition_finite p (⊤ : Subfield κ) (fun x _ => mem_coe_top_subfield x)
    (Q' l₀) P (fun _ _ => mem_coe_top_subfield _) (fun _ _ => mem_coe_top_subfield _) (fun i => (h1 i).1)
  have eF : ∀ z : Fin e → κ,
      Θa (fun i => evalAdditive p (P i) (z i)) = Θb (fun l => ∑ i, evalAdditive p (Q i l) (z i)) := by
    refine isAdditive_ext ?_ ?_ ?_
    · intro s t
      beta_reduce
      rw [← ha]; congr 1; funext i; simp [evalAdditive_add_right]
    · intro s t
      beta_reduce
      rw [← hb]; congr 1; funext l; simp [evalAdditive_add_right, Finset.sum_add_distrib]
    · intro i s
      have e1 : (fun i' => evalAdditive p (P i') ((Pi.single i s : Fin e → κ) i')) = Pi.single i (evalAdditive p (P i) s) := by
        funext i'
        by_cases h : i' = i
        · subst h; simp
        · simp [h, evalAdditive_zero_right]
      have e2 : (fun l => ∑ i', evalAdditive p (Q i' l) ((Pi.single i s : Fin e → κ) i')) =
          fun l => evalAdditive p (Q i l) s := by
        funext l
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb, evalAdditive_zero_right])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [e1, e2, sa, (h1 i).2]
  have key : (Pi.single l₀ (additivePolyComp p (P' l₀) u) : Fin e → κ[X]) = fun l => ∑ i, additivePolyComp p (Q i l) (R i) := by
    refine eq_of_forall_evalAdditive_eq hb nb fun t => ?_
    have e3 : (fun l => evalAdditive p ((Pi.single l₀ (additivePolyComp p (P' l₀) u) : Fin e → κ[X]) l) t) =
        Pi.single l₀ (evalAdditive p (additivePolyComp p (P' l₀) u) t) := by
      funext l
      by_cases h : l = l₀
      · subst h; simp
      · simp [h]
    have e4 : (fun i => evalAdditive p (Q' l₀ i) (evalAdditive p u t)) = fun i => evalAdditive p (P i) (evalAdditive p (R i) t) := by
      funext i; rw [← evalAdditive_additivePolyComp, hR, evalAdditive_additivePolyComp]
    rw [e3, sb, evalAdditive_additivePolyComp, (h2 l₀).2, e4, eF]
    congr 1; funext l; simp [evalAdditive_sum_left, evalAdditive_additivePolyComp]
  let χ : Fin e → κ[X] := fun l => C (c l)
  have eP : additivePolyComp p (C (c l₀)) (additivePolyComp p (P' l₀) u) = ∑ i, additivePolyComp p (sumSkewComp p χ (Q i)) (R i) := by
    refine evalAdditive_ext p fun t => ?_
    have hk := fun l => congrArg (fun a => evalAdditive p a t) (congrFun key l)
    simp only [evalAdditive_additivePolyComp, evalAdditive_C, evalAdditive_sum_left, evalAdditive_sumSkewComp, evalCharacter, χ] at hk ⊢
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← hk]
    rw [Finset.sum_eq_single l₀ (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [evalAdditive_additivePolyComp]
  set W := additivePolyComp p (P' l₀) u
  have W0 : W ≠ 0 := additivePolyComp_ne_zero p (h2 l₀).1 u0
  have lhs : (additivePolyComp p (C (c l₀)) W).coeff (0 + W.natDegree) ≠ 0 := by
    rw [coeff_additivePolyComp p _ _ (by simp) le_rfl]
    simpa using And.intro hl₀ (leadingCoeff_ne_zero.2 W0)
  refine lhs ?_
  rw [eP, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases r0 : R i = 0
  · simp [r0]
  have dle : (P i).natDegree + (R i).natDegree ≤ W.natDegree := by
    have := congrArg natDegree (hR i)
    rw [natDegree_additivePolyComp p (h1 i).1 r0] at this
    rw [← this]
    refine (natDegree_additivePolyComp_le p _ _).trans ?_
    rw [natDegree_additivePolyComp p (h2 l₀).1 u0]
    exact Nat.add_le_add_right (d2 l₀ i) _
  have hV : (sumSkewComp p χ (Q i)).natDegree ≤ (P i).natDegree := by
    have := natDegree_sumSkewComp_le p χ (Q i) (d1 i)
    rwa [characterDegree_C, zero_add] at this
  have e5 : 0 + W.natDegree = (P i).natDegree + (W.natDegree - (P i).natDegree) := by omega
  rw [e5, coeff_additivePolyComp p _ _ hV (by omega)]
  have hc0 : (sumSkewComp p χ (Q i)).coeff (P i).natDegree = 0 := by
    have := coeff_sumSkewComp p χ (Q i) (d1 i)
    rw [characterDegree_C, zero_add] at this
    rw [this]
    have := congrFun hc i
    simpa [Matrix.mulVec, dotProduct, χ] using this
  rw [hc0, zero_mul]

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
