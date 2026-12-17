import Desingularization.SemistableReduction.InitialFrames.MonomialApproximation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

lemma eq_zero_of_norm_le_geometric {F : Type u} [NormedField F] {x : F} {θ A : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ N : ℕ, ‖x‖ ≤ θ ^ N * A) : x = 0 := by
  by_contra hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hA : 0 < A := by
    have := h 0
    simp at this
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx' hA) hθ1
  have := h N
  rw [lt_div_iff₀ hA] at hN
  linarith

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u)) (hb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (b u) ≤ 1)
include hτ hτR hb hb1

theorem exists_eq_sum_comp_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F)))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
      f = ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u := by
  classical
  choose C hC hE using fun g : {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} => exists_approx_sum_comp_mul hτ hτR hb hθ0 hmono g.2
  let nx : {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} → {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} := fun g =>
    ⟨g.1 - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C g u) * b u, isRestricted_sub g.2 (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hC g u).1)⟩
  let sq : ℕ → {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} := fun n => nx^[n] ⟨f, hf⟩
  have sq_succ : ∀ n, sq (n + 1) = nx (sq n) := fun n => Function.iterate_succ_apply' nx n _
  set A := Desingularization.NonarchimedeanAnalysis.supNorm f
  have hA : 0 ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hsq : ∀ n, Desingularization.NonarchimedeanAnalysis.supNorm (sq n).1 ≤ θ ^ n * A := by
    intro n
    induction n with
    | zero => simp [sq, A]
    | succ n ih =>
      rw [sq_succ]
      refine (hE (sq n)).trans ?_
      rw [pow_succ]
      nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (sq n).1]
  set cn : ℕ → ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun n => C (sq n)
  have hcn : ∀ n u, Desingularization.NonarchimedeanAnalysis.IsRestricted (cn n u) ∧ ∀ I, ‖coeff I (cn n u)‖ ≤ θ ^ n * A := fun n u =>
    ⟨(hC (sq n) u).1, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (hC (sq n) u).1) I).trans ((hC (sq n) u).2.trans (hsq n))⟩
  have hgeo : Summable fun n : ℕ => θ ^ n * A :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_right A
  have hsum : ∀ u I, Summable fun n => coeff I (cn n u) := fun u I =>
    Summable.of_norm_bounded hgeo fun n => (hcn n u).2 I
  let c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u I => ∑' n, coeff I (cn n u)
  have hcI : ∀ u I, coeff I (c u) = ∑' n, coeff I (cn n u) := fun u I => rfl
  let R : ℕ → ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun N u => c u - ∑ n ∈ Finset.range N, cn n u
  have hR : ∀ N u I, ‖coeff I (R N u)‖ ≤ θ ^ N * A := by
    intro N u I
    have h1 : coeff I (R N u) = ∑' n, coeff I (cn (n + N) u) := by
      simp only [R, map_sub, map_sum, hcI]
      rw [← (hsum u I).sum_add_tsum_nat_add N]
      ring
    rw [h1]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => (hcn (n + N) u).2 I |>.trans ?_
    rw [pow_add]
    have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    calc θ ^ n * θ ^ N * A = θ ^ n * (θ ^ N * A) := by ring
      _ ≤ 1 * (θ ^ N * A) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = θ ^ N * A := one_mul _
  have hPr : ∀ N u, Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ n ∈ Finset.range N, cn n u) := fun N u =>
    isRestricted_sum _ _ fun n _ => (hcn n u).1
  have hcR : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) := by
    intro u ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (A + 1)) hθ1
    have hN' : θ ^ N * A < ε := by
      rw [lt_div_iff₀ (by linarith)] at hN
      nlinarith [pow_nonneg hθ0.le N]
    refine (hPr N u ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    have e1 : coeff I (c u) = coeff I (∑ n ∈ Finset.range N, cn n u) + coeff I (R N u) := by
      simp only [R, map_sub]
      ring
    have h2 := hR N u I
    have h3 := IsUltrametricDist.norm_add_le_max (coeff I (∑ n ∈ Finset.range N, cn n u)) (coeff I (R N u))
    rw [← e1] at h3
    rcases le_max_iff.1 h3 with h | h <;> [linarith; linarith]
  have hRr : ∀ N u, Desingularization.NonarchimedeanAnalysis.IsRestricted (R N u) := fun N u => isRestricted_sub (hcR u) (hPr N u)
  have hRs : ∀ N u, Desingularization.NonarchimedeanAnalysis.supNorm (R N u) ≤ θ ^ N * A := fun N u =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) (hR N u)
  refine ⟨c, fun u => ⟨hcR u, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hA fun I => ?_⟩, ?_⟩
  · rw [hcI]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hA fun n => (hcn n u).2 I |>.trans ?_
    have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have htel : ∀ N, f = ∑ n ∈ Finset.range N, ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (cn n u) * b u + (sq N).1 := by
    intro N
    induction N with
    | zero => simp [sq]
    | succ N ih =>
      rw [Finset.sum_range_succ, sq_succ]
      simp only [nx, cn] at ih ⊢
      rw [ih]
      abel
  rw [← sub_eq_zero]
  ext I
  rw [map_zero]
  refine eq_zero_of_norm_le_geometric hθ0.le hθ1 (A := A) fun N => ?_
  have hD : f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u = (sq N).1 - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) * b u := by
    have hc' : ∀ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) = ∑ n ∈ Finset.range N, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (cn n u) + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) := by
      intro u
      have : c u = ∑ n ∈ Finset.range N, cn n u + R N u := by
        simp only [R]
        abel
      rw [this, Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.comp_add hτ (hPr N u) (hRr N u), comp_sum hτ _ _ fun n _ => (hcn n u).1]
    conv_lhs => rw [htel N]
    simp_rw [hc', add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    abel
  rw [hD]
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) * b u) := isRestricted_sum_comp_mul hτ hτR hb _ fun u => hRr N u
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (isRestricted_sub (sq N).2 hX)) I).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (isBounded_of_isRestricted (sq N).2) (isBounded_of_isRestricted hX)).trans
    (max_le (hsq N) ?_))
  refine supNorm_sum_le _ _ (by positivity) (fun u _ => isBounded_of_isRestricted (isRestricted_mul (isRestricted_comp hτ hτR (hRr N u)) (hb u)))
    fun u _ => ?_
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (isBounded_of_isRestricted (isRestricted_comp hτ hτR (hRr N u))) (isBounded_of_isRestricted (hb u))).trans ?_
  have h1 := (Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.supNorm_comp_le hτ (isBounded_of_isRestricted (hRr N u))).trans (hRs N u)
  nlinarith [hb1 u, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (b u), pow_nonneg hθ0.le N]

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
