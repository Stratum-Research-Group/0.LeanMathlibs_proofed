import Desingularization.SemistableReduction.InitialFrames.PolynomialApproximation
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M : ℕ} {x' : Fin M → P}

def restrictedRelations (ι : F →+* P) (x' : Fin M → P) : Set (Fin 1 → MvPowerSeries (Fin M) F) :=
  {f | Desingularization.NonarchimedeanAnalysis.IsRestricted (f 0) ∧ evalSeries ι x' (f 0) = 0}

lemma exists_generators_restrictedRelations (hTateDivisionWithBounds : TateDivisionWithBounds.{u}) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx' : ∀ b, ‖x' b‖ ≤ 1) :
    ∃ (t : ℕ) (g : Fin t → Fin 1 → MvPowerSeries (Fin M) F), (∀ l, g l ∈ restrictedRelations ι x') ∧
      ∀ f ∈ restrictedRelations ι x', ∃ c : Fin t → MvPowerSeries (Fin M) F, (∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (c l)) ∧
        f = ∑ l, c l • g l ∧ ∀ l i, Desingularization.NonarchimedeanAnalysis.supNorm (c l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l i) ≤ ⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (f i') := by
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  apply hTateDivisionWithBounds F M 1 (restrictedRelations ι x')
  · intro f hf i
    rw [Subsingleton.elim i 0]
    exact hf.1
  · exact ⟨isRestr_zero, evalSeries_zero⟩
  · intro f hf g hg
    refine ⟨isRestricted_add hf.1 hg.1, ?_⟩
    rw [Pi.add_apply, evalSeries_add hι h1P hx' hf.1 hg.1, hf.2, hg.2, add_zero]
  · intro c hc f hf
    refine ⟨?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul]
      exact isRestricted_mul hc hf.1
    · rw [Pi.smul_apply, smul_eq_mul, evalSeries_mul hι h1P hx' hc hf.1, hf.2, mul_zero]

set_option maxHeartbeats 1600000 in
theorem exists_degree_bound_approx_by_relations (hTateDivisionWithBounds : TateDivisionWithBounds.{u}) (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : F, ‖c‖ = r)
    (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx' : ∀ b, ‖x' b‖ ≤ 1)
    (hJ : ∀ c : TateAlgebra (Fin M) F, tateEval ι x' c = 0 → c ∈ closedRelationIdeal ι x')
    (haff : ∀ G : MvPolynomial (Fin M) F, ‖MvPolynomial.eval₂ ι x' G‖ < 1 →
      ∃ c : TateAlgebra (Fin M) F, ‖c‖ < 1 ∧ tateEval ι x' c = MvPolynomial.eval₂ ι x' G) :
    ∃ N : ℕ, ∀ G : MvPolynomial (Fin M) F, ‖(ofPolynomial G : TateAlgebra (Fin M) F)‖ ≤ 1 →
      ‖MvPolynomial.eval₂ ι x' G‖ < 1 → ∃ (r : ℕ) (Rr H : Fin r → MvPolynomial (Fin M) F),
        (∀ s, ‖(ofPolynomial (Rr s) : TateAlgebra (Fin M) F)‖ ≤ 1 ∧ ‖(ofPolynomial (H s) : TateAlgebra (Fin M) F)‖ ≤ 1) ∧
        (∀ s, (Rr s).totalDegree ≤ N ∧ MvPolynomial.eval₂ ι x' (Rr s) = 0) ∧
        ‖(ofPolynomial (G - ∑ s, H s * Rr s) : TateAlgebra (Fin M) F)‖ < 1 := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨t, g, hg, hdec⟩ := exists_generators_restrictedRelations hTateDivisionWithBounds hι hx'
  let gl : Fin t → TateAlgebra (Fin M) F := fun l => mkOfIsRestr (g l 0) (hg l).1
  have hgJ : ∀ l, gl l ∈ closedRelationIdeal ι x' := fun l => hJ _ (hg l).2
  have hA : ∀ l, ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧
      (gl l ≠ 0 → ‖gl l - ofPolynomial A‖ < ‖gl l‖) := by
    intro l
    by_cases h0 : gl l = 0
    · exact ⟨0, by simp, fun h => absurd h0 h⟩
    · obtain ⟨A, hA1, hA2⟩ := exists_polynomial_near_of_mem_closedRelationIdeal (gl l) (hgJ l) (norm_pos_iff.2 h0)
      exact ⟨A, hA1, fun _ => hA2⟩
  choose A hA0 hA1 using hA
  have hπ : ∀ l, ∃ c : F, ‖c‖ = ‖gl l‖ := fun l => honto _ (norm_nonneg _)
  choose π hπ using hπ
  refine ⟨Finset.univ.sup fun l => (A l).totalDegree, fun G hG1 hGx => ?_⟩
  obtain ⟨c, hc1, hc⟩ := haff G hGx
  set f : TateAlgebra (Fin M) F := ofPolynomial G - c with hf
  have hf0 : tateEval ι x' f = 0 := by
    rw [hf, ← tateEvalRingHom_apply hι h1P hx', map_sub, tateEvalRingHom_apply, tateEvalRingHom_apply, tateEval_ofPolynomial, hc, sub_self]
  have hfn : ‖f‖ ≤ 1 := by
    rw [hf, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hG1 (by rw [norm_neg]; exact hc1.le))
  obtain ⟨a, ha, hfa, hab⟩ := hdec (fun _ => toSeries f) ⟨isRestr_toSeries f, hf0⟩
  let al : Fin t → TateAlgebra (Fin M) F := fun l => mkOfIsRestr (a l) (ha l)
  have hsup : (⨆ i' : Fin 1, Desingularization.NonarchimedeanAnalysis.supNorm ((fun _ : Fin 1 => toSeries f) i')) = ‖f‖ := by
    rw [ciSup_const]; rfl
  have hab' : ∀ l, ‖al l‖ * ‖gl l‖ ≤ 1 := fun l => by
    have := hab l 0
    rw [hsup] at this
    exact this.trans hfn
  have hfsum : f = ∑ l, al l * gl l := by
    apply toSeries_injective
    have := congrFun hfa 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, toSeries_add, ih]; rfl
  have hH : ∀ l, ∃ Hl : MvPolynomial (Fin M) F, ‖al l * tateConst (π l) - ofPolynomial Hl‖ ≤ 1 / 2 :=
    fun l => exists_ofPolynomial_near _ (by norm_num)
  choose H hH using hH
  have hCt : ∀ c : F, (ofPolynomial (MvPolynomial.C c) : TateAlgebra (Fin M) F) = tateConst c := fun c =>
    MvPolynomial.eval₂_C _ _ _
  have hterm : ∀ l, ‖al l * gl l - ofPolynomial (H l) * ofPolynomial (MvPolynomial.C (π l)⁻¹ * A l)‖ < 1 := by
    intro l
    rw [map_mul ofPolynomial (MvPolynomial.C _), hCt]
    by_cases h0 : gl l = 0
    · have : π l = 0 := norm_eq_zero.1 (by rw [hπ, h0, norm_zero])
      rw [h0, this, inv_zero, map_zero, zero_mul, mul_zero, mul_zero, sub_zero, norm_zero]
      exact one_pos
    · have hc0 : π l ≠ 0 := by
        intro h
        apply h0
        rw [← norm_eq_zero, ← hπ, h, norm_zero]
      have hA' := hA1 l h0
      have hnA : ‖ofPolynomial (A l)‖ = ‖gl l‖ := norm_eq_of_norm_sub_lt hA'
      have e0 : al l * ofPolynomial (A l) = al l * tateConst (π l) * (tateConst (π l)⁻¹ * ofPolynomial (A l)) := by
        rw [mul_assoc, ← mul_assoc (tateConst (π l) : TateAlgebra (Fin M) F), ← map_mul, mul_inv_cancel₀ hc0,
          map_one, one_mul]
      have e : al l * gl l - ofPolynomial (H l) * (tateConst (π l)⁻¹ * ofPolynomial (A l)) = al l * (gl l - ofPolynomial (A l)) +
          (al l * tateConst (π l) - ofPolynomial (H l)) * (tateConst (π l)⁻¹ * ofPolynomial (A l)) := by
        rw [mul_sub, sub_mul, ← e0]; abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · calc ‖al l * (gl l - ofPolynomial (A l))‖ ≤ ‖al l‖ * ‖gl l - ofPolynomial (A l)‖ := norm_mul_le _ _
          _ < 1 := by
            rcases (norm_nonneg (al l)).eq_or_lt with h | h
            · rw [← h, zero_mul]; exact one_pos
            · exact (mul_lt_mul_of_pos_left hA' h).trans_le (hab' l)
      · have hn1 : ‖tateConst (π l)⁻¹ * ofPolynomial (A l)‖ ≤ 1 := by
          calc ‖tateConst (π l)⁻¹ * ofPolynomial (A l)‖
              ≤ ‖(tateConst (π l)⁻¹ : TateAlgebra (Fin M) F)‖ * ‖ofPolynomial (A l)‖ := norm_mul_le _ _
            _ = 1 := by
              rw [norm_tateConst, norm_inv, hπ, hnA, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        calc ‖(al l * tateConst (π l) - ofPolynomial (H l)) * (tateConst (π l)⁻¹ * ofPolynomial (A l))‖
            ≤ ‖al l * tateConst (π l) - ofPolynomial (H l)‖ * ‖tateConst (π l)⁻¹ * ofPolynomial (A l)‖ := norm_mul_le _ _
          _ ≤ 1 / 2 * 1 := mul_le_mul (hH l) hn1 (norm_nonneg _) (by norm_num)
          _ < 1 := by norm_num
  refine ⟨t, fun l => MvPolynomial.C (π l)⁻¹ * A l, H, fun l => ⟨?_, ?_⟩, fun l => ⟨?_, ?_⟩, ?_⟩
  · rw [map_mul ofPolynomial (MvPolynomial.C _), hCt]
    by_cases h0 : gl l = 0
    · have : π l = 0 := norm_eq_zero.1 (by rw [hπ, h0, norm_zero])
      rw [this, inv_zero, map_zero, zero_mul, norm_zero]
      exact zero_le_one
    · calc ‖tateConst (π l)⁻¹ * ofPolynomial (A l)‖
          ≤ ‖(tateConst (π l)⁻¹ : TateAlgebra (Fin M) F)‖ * ‖ofPolynomial (A l)‖ := norm_mul_le _ _
        _ = 1 := by
          rw [norm_tateConst, norm_inv, hπ, norm_eq_of_norm_sub_lt (hA1 l h0),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        _ ≤ 1 := le_rfl
  · have h2 : ‖al l * tateConst (π l)‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by rw [norm_tateConst, hπ]; exact hab' l)
    have : ofPolynomial (H l) = al l * tateConst (π l) - (al l * tateConst (π l) - ofPolynomial (H l)) := by abel
    rw [this, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h2 (by rw [norm_neg]; exact (hH l).trans (by norm_num)))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact Finset.le_sup (f := fun l => (A l).totalDegree) (Finset.mem_univ l))
  · rw [MvPolynomial.eval₂_mul, hA0, mul_zero]
  · have hexpr : (ofPolynomial (G - ∑ s, H s * (MvPolynomial.C (π s)⁻¹ * A s)) : TateAlgebra (Fin M) F) =
        c + ∑ l, (al l * gl l - ofPolynomial (H l) * ofPolynomial (MvPolynomial.C (π l)⁻¹ * A l)) := by
      rw [map_sub, map_sum, Finset.sum_sub_distrib, ← hfsum, hf]
      simp only [map_mul]
      abel
    rw [hexpr]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc1 (norm_sum_lt_one _ hterm))

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
