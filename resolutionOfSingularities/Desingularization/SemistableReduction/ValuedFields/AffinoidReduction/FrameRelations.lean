import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RelationApproximation
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M : ℕ} {x' : Fin M → P}

def relationSet (ι : F →+* P) (x' : Fin M → P) : Set (Fin 1 → MvPowerSeries (Fin M) F) :=
  {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f 0) ∧ evalRing ι x' (f 0) = 0}

lemma relationSet_span_eq (hTateAlgebra : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.tateAlgebra.{u}) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx' : ∀ b, ‖x' b‖ ≤ 1) :
    ∃ (t : ℕ) (g : Fin t → Fin 1 → MvPowerSeries (Fin M) F), (∀ l, g l ∈ relationSet ι x') ∧
      ∀ f ∈ relationSet ι x', ∃ c : Fin t → MvPowerSeries (Fin M) F, (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c l)) ∧
        f = ∑ l, c l • g l ∧ ∀ l i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c l) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g l i) ≤ ⨆ i', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f i') := by
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  apply hTateAlgebra F M 1 (relationSet ι x')
  · intro f hf i; rw [Subsingleton.elim i 0]; exact hf.1
  · exact ⟨Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero, evalRestricted_zero⟩
  · intro f hf g hg
    refine ⟨isRestricted_add hf.1 hg.1, ?_⟩
    rw [Pi.add_apply, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add hι h1P hx' hf.1 hg.1, hf.2, hg.2, add_zero]
  · intro c hc f hf
    refine ⟨?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul]; exact isRestricted_mul hc hf.1
    · rw [Pi.smul_apply, smul_eq_mul, evalRestricted_mul hι h1P hx' hc hf.1, hf.2, mul_zero]

set_option maxHeartbeats 1600000 in
theorem relations_of_frame (hTateAlgebra : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.tateAlgebra.{u}) (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : F, ‖c‖ = r)
    (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx' : ∀ b, ‖x' b‖ ≤ 1)
    (hJ : ∀ c : TateCarrier (Fin M) F, tateEval ι x' c = 0 → c ∈ relationIdeal ι x')
    (haff : ∀ G : MvPolynomial (Fin M) F, ‖MvPolynomial.eval₂ ι x' G‖ < 1 →
      ∃ c : TateCarrier (Fin M) F, ‖c‖ < 1 ∧ tateEval ι x' c = MvPolynomial.eval₂ ι x' G) :
    ∃ N : ℕ, ∀ G : MvPolynomial (Fin M) F, ‖(tatePolynomial G : TateCarrier (Fin M) F)‖ ≤ 1 →
      ‖MvPolynomial.eval₂ ι x' G‖ < 1 → ∃ (r : ℕ) (Rr H : Fin r → MvPolynomial (Fin M) F),
        (∀ s, ‖(tatePolynomial (Rr s) : TateCarrier (Fin M) F)‖ ≤ 1 ∧ ‖(tatePolynomial (H s) : TateCarrier (Fin M) F)‖ ≤ 1) ∧
        (∀ s, (Rr s).totalDegree ≤ N ∧ MvPolynomial.eval₂ ι x' (Rr s) = 0) ∧
        ‖(tatePolynomial (G - ∑ s, H s * Rr s) : TateCarrier (Fin M) F)‖ < 1 := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨t, g, hg, hdec⟩ := relationSet_span_eq hTateAlgebra hι hx'
  let gl : Fin t → TateCarrier (Fin M) F := fun l => mkExtension (g l 0) (hg l).1
  have hgJ : ∀ l, gl l ∈ relationIdeal ι x' := fun l => hJ _ (hg l).2
  have hA : ∀ l, ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧
      (gl l ≠ 0 → ‖gl l - tatePolynomial A‖ < ‖gl l‖) := by
    intro l
    by_cases h0 : gl l = 0
    · exact ⟨0, by simp, fun h => absurd h0 h⟩
    · obtain ⟨A, hA1, hA2⟩ := approx_relations (gl l) (hgJ l) (norm_pos_iff.2 h0)
      exact ⟨A, hA1, fun _ => hA2⟩
  choose A hA0 hA1 using hA
  have hπ : ∀ l, ∃ c : F, ‖c‖ = ‖gl l‖ := fun l => honto _ (norm_nonneg _)
  choose π hπ using hπ
  refine ⟨Finset.univ.sup fun l => (A l).totalDegree, fun G hG1 hGx => ?_⟩
  obtain ⟨c, hc1, hc⟩ := haff G hGx
  set f : TateCarrier (Fin M) F := tatePolynomial G - c with hf
  have hf0 : tateEval ι x' f = 0 := by
    rw [hf, ← evalHom_apply hι h1P hx', _root_.map_sub, evalHom_apply, evalHom_apply, eval_polynomial, hc, sub_self]
  have hfn : ‖f‖ ≤ 1 := by
    rw [hf, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hG1 (by rw [norm_neg]; exact hc1.le))
  obtain ⟨a, ha, hfa, hab⟩ := hdec (fun _ => series f) ⟨isRestricted_series f, hf0⟩
  let al : Fin t → TateCarrier (Fin M) F := fun l => mkExtension (a l) (ha l)
  have hsup : (⨆ i' : Fin 1, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((fun _ : Fin 1 => series f) i')) = ‖f‖ := by
    rw [ciSup_const]; rfl
  have hab' : ∀ l, ‖al l‖ * ‖gl l‖ ≤ 1 := fun l => by
    have := hab l 0; rw [hsup] at this; exact this.trans hfn
  have hfsum : f = ∑ l, al l * gl l := by
    apply series_injective
    have := congrFun hfa 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, series_add, ih]; rfl
  have hH : ∀ l, ∃ Hl : MvPolynomial (Fin M) F, ‖al l * tateCoeff (π l) - tatePolynomial Hl‖ ≤ 1 / 2 :=
    fun l => exists_polynomial_near _ (by norm_num)
  choose H hH using hH
  have hCt : ∀ c : F, (tatePolynomial (MvPolynomial.C c) : TateCarrier (Fin M) F) = tateCoeff c := fun c =>
    MvPolynomial.eval₂_C _ _ _
  have hterm : ∀ l, ‖al l * gl l - tatePolynomial (H l) * tatePolynomial (MvPolynomial.C (π l)⁻¹ * A l)‖ < 1 := by
    intro l
    rw [_root_.map_mul tatePolynomial (MvPolynomial.C _), hCt]
    by_cases h0 : gl l = 0
    · have : π l = 0 := norm_eq_zero.1 (by rw [hπ, h0, norm_zero])
      rw [h0, this, inv_zero, _root_.map_zero, zero_mul, mul_zero, mul_zero, sub_zero, norm_zero]
      exact one_pos
    · have hc0 : π l ≠ 0 := by intro h; apply h0; rw [← norm_eq_zero, ← hπ, h, norm_zero]
      have hA' := hA1 l h0
      have hnA : ‖tatePolynomial (A l)‖ = ‖gl l‖ := norm_eq_of_norm_sub_lt hA'
      have e0 : al l * tatePolynomial (A l) = al l * tateCoeff (π l) * (tateCoeff (π l)⁻¹ * tatePolynomial (A l)) := by
        rw [mul_assoc, ← mul_assoc (tateCoeff (π l) : TateCarrier (Fin M) F), ← _root_.map_mul, mul_inv_cancel₀ hc0,
          map_one, one_mul]
      have e : al l * gl l - tatePolynomial (H l) * (tateCoeff (π l)⁻¹ * tatePolynomial (A l)) = al l * (gl l - tatePolynomial (A l)) +
          (al l * tateCoeff (π l) - tatePolynomial (H l)) * (tateCoeff (π l)⁻¹ * tatePolynomial (A l)) := by
        rw [mul_sub, sub_mul, ← e0]; abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · calc ‖al l * (gl l - tatePolynomial (A l))‖ ≤ ‖al l‖ * ‖gl l - tatePolynomial (A l)‖ := norm_mul_le _ _
          _ < 1 := by
            rcases (norm_nonneg (al l)).eq_or_lt with h | h
            · rw [← h, zero_mul]; exact one_pos
            · exact (mul_lt_mul_of_pos_left hA' h).trans_le (hab' l)
      · have hn1 : ‖tateCoeff (π l)⁻¹ * tatePolynomial (A l)‖ ≤ 1 := by
          calc ‖tateCoeff (π l)⁻¹ * tatePolynomial (A l)‖ ≤ ‖(tateCoeff (π l)⁻¹ : TateCarrier (Fin M) F)‖ * ‖tatePolynomial (A l)‖ := norm_mul_le _ _
            _ = 1 := by
              rw [norm_C, norm_inv, hπ, hnA, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        calc ‖(al l * tateCoeff (π l) - tatePolynomial (H l)) * (tateCoeff (π l)⁻¹ * tatePolynomial (A l))‖
            ≤ ‖al l * tateCoeff (π l) - tatePolynomial (H l)‖ * ‖tateCoeff (π l)⁻¹ * tatePolynomial (A l)‖ := norm_mul_le _ _
          _ ≤ 1 / 2 * 1 := mul_le_mul (hH l) hn1 (norm_nonneg _) (by norm_num)
          _ < 1 := by norm_num
  refine ⟨t, fun l => MvPolynomial.C (π l)⁻¹ * A l, H, fun l => ⟨?_, ?_⟩, fun l => ⟨?_, ?_⟩, ?_⟩
  · rw [_root_.map_mul tatePolynomial (MvPolynomial.C _), hCt]
    by_cases h0 : gl l = 0
    · have : π l = 0 := norm_eq_zero.1 (by rw [hπ, h0, norm_zero])
      rw [this, inv_zero, _root_.map_zero, zero_mul, norm_zero]; exact zero_le_one
    · calc ‖tateCoeff (π l)⁻¹ * tatePolynomial (A l)‖ ≤ ‖(tateCoeff (π l)⁻¹ : TateCarrier (Fin M) F)‖ * ‖tatePolynomial (A l)‖ := norm_mul_le _ _
        _ = 1 := by
          rw [norm_C, norm_inv, hπ, norm_eq_of_norm_sub_lt (hA1 l h0),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        _ ≤ 1 := le_rfl
  · have h2 : ‖al l * tateCoeff (π l)‖ ≤ 1 := (norm_mul_le _ _).trans (by rw [norm_C, hπ]; exact hab' l)
    have : tatePolynomial (H l) = al l * tateCoeff (π l) - (al l * tateCoeff (π l) - tatePolynomial (H l)) := by abel
    rw [this, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h2 (by rw [norm_neg]; exact (hH l).trans (by norm_num)))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact Finset.le_sup (f := fun l => (A l).totalDegree) (Finset.mem_univ l))
  · rw [MvPolynomial.eval₂_mul, hA0, mul_zero]
  · have hexpr : (tatePolynomial (G - ∑ s, H s * (MvPolynomial.C (π s)⁻¹ * A s)) : TateCarrier (Fin M) F) =
        c + ∑ l, (al l * gl l - tatePolynomial (H l) * tatePolynomial (MvPolynomial.C (π l)⁻¹ * A l)) := by
      rw [_root_.map_sub, _root_.map_sum, Finset.sum_sub_distrib, ← hfsum, hf]
      simp only [_root_.map_mul]
      abel
    rw [hexpr]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc1 (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.norm_sum_lt_one _ hterm))

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
