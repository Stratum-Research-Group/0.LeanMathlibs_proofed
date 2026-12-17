import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiesOverPoint
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

lemma valuation_eq (Y : ChartDatum p η t j hj κ) (r : ℝ) (hr : 0 ≤ r) : ∃ x ∈ Y.Kj, ‖x‖ = r := by
  obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
  refine ⟨x, ?_, hxr⟩
  rw [Y.Kj_eq]
  exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ hx)

lemma lift_one (Y : ChartDatum p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {q : ℕ} (D : Fin q → P) (hp : Fin q → Y.S.M) (hD : ∀ k, D k ∈ Y.Kj) (h : Y.S.M)
    (heq : η h = ∑ k, D k * η (hp k)) : Y.Hj.ex h = ∑ k, D k • Y.Hj.ex (hp k) := by
  have := lift_rel Y hT1 hT2 hT3 (Fin.cons 1 fun k => -D k) (Fin.cons h hp) (fun s => by
      refine Fin.cases ?_ (fun k => ?_) s
      · simp only [Fin.cons_zero]; exact Y.Kj.one_mem
      · simp only [Fin.cons_succ]; exact Y.Kj.neg_mem (hD k))
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
          Finset.sum_neg_distrib]; rw [heq]; ring)
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib] at this
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)

theorem norm_small (Y : ChartDatum p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hmov : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), (∀ s, c s ∈ Y.Kj) →
      ‖∑ s, c s * η (h s)‖ ≤ 1 → ‖∑ s, c s * (evalAt z (Y.Hj.ex (h s)) - η (h s))‖ < 1) :
    ∀ l, ‖z l‖ < 1 := by
  have := completeSpace_of_inverseLimit Y
  intro l
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Y.Hj.coord l)
  have h0 : ∀ m, ‖(0 : Fin n → P) m‖ < 1 := fun m => by simp
  obtain ⟨r, y, h, hX, -⟩ := rep_finsupp (Q := quotientPoint Y h0) cf
  rw [hcf] at hX
  obtain ⟨q, hp, A, hA, ho, hsp⟩ := gramSchmidt_orthogonal Y.Kj_sph (valuation_eq Y) (fun h : Y.S.M => η h) r h
  choose B hB hBeq using hsp
  set F : Fin q → series (n - j) P := fun i => ∑ k, A i k • Y.Hj.ex (hp k) with hF
  have hFr : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F i) := fun i => by
    simpa [hF] using isRestricted_sum_smul Finset.univ (A i) (fun k => Y.Hj.ex (hp k)) fun k => Y.Hj.restr _
  have hlift : ∀ s, Y.Hj.ex (h s) = ∑ i, B s i • F i := by
    intro s
    have heq : η (h s) = ∑ k, (∑ i, B s i * A i k) * η (hp k) := by
      rw [hBeq s]; simp only [rowVector, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [lift_one Y hT1 hT2 hT3 _ hp (fun k => Y.Kj.sum_mem fun i _ => Y.Kj.mul_mem (hB s i) (hA i k))
      (h s) heq]
    simp only [hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  set Yc : Fin q → P := fun i => ∑ s, y s * B s i with hYc
  have hXF : (X l : series (n - j) P) = ∑ i, Yc i • F i := by
    rw [hX]; simp_rw [hlift, Finset.smul_sum, smul_smul, hYc, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hcart : ∀ i, ‖Yc i‖ ≤ 1 := by
    intro i
    have := Y.divisor_isCartier q hp (fun a b => ⟨A a b, hA a b⟩)
      (fun yy a => ho.2 (fun b => (yy b : P)) (fun b => (yy b).2) a) Yc i
    refine this.trans (le_of_eq ?_)
    rw [← supNorm_X (E := P) l, hXF]
  have hconst : ∀ i, constantCoeff (F i) = rowVector A hp (fun h : Y.S.M => η h) i := by
    intro i; simp only [hF, map_sum, rowVector]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, Y.Hj.const]
  have e0 : ∑ i, Yc i * rowVector A hp (fun h : Y.S.M => η h) i = 0 := by
    have := congrArg constantCoeff hXF
    rw [constantCoeff_X, map_sum] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, hconst]
  have ez : z l = ∑ i, Yc i * (evalAt z (F i) - rowVector A hp (fun h : Y.S.M => η h) i) := by
    rw [← eval_X z l, hXF, eval_sum_smul hz _ _ _ hFr]
    simp only [mul_sub, Finset.sum_sub_distrib, e0, sub_zero]
  have eF : ∀ i, evalAt z (F i) - rowVector A hp (fun h : Y.S.M => η h) i =
      ∑ k, A i k * (evalAt z (Y.Hj.ex (hp k)) - η (hp k)) := by
    intro i
    rw [hF]; simp only
    rw [eval_sum_smul hz _ _ _ fun k => Y.Hj.restr _]
    simp only [rowVector, mul_sub, Finset.sum_sub_distrib]
  rw [ez]
  refine norm_sum_lt_one _ _ fun i => ?_
  rw [eF, norm_mul]
  have := hmov q (A i) hp (hA i) (ho.1 i)
  calc _ ≤ 1 * ‖∑ k, A i k * (evalAt z (Y.Hj.ex (hp k)) - η (hp k))‖ :=
        mul_le_mul_of_nonneg_right (hcart i) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
