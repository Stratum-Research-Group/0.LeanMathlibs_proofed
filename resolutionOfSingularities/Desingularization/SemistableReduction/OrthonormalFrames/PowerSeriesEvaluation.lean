import Desingularization.SemistableReduction.OrthonormalFrames.PowerSeriesRestriction
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Set

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q]

lemma norm_evalAt_sub_constantCoeff_le {a : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) {f : MvPowerSeries σ Q} {c : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ c) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ ≤ ρ * c := by
  have hc : 0 ≤ c := le_trans (norm_nonneg _) (hf 0)
  have ha1 : ∀ m, ‖a m‖ < 1 := fun m => lt_of_le_of_lt (ha m) hρ1
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨c, hf⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C a (constantCoeff f), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha1 hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hc)
  intro I
  by_cases hI : I = 0
  · subst hI
    simp [coeff_zero_eq_constantCoeff_apply]
    exact mul_nonneg hρ0 hc
  · rw [norm_mul]
    have h1 : ‖coeff I (f - C (constantCoeff f))‖ ≤ c := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hf I
    have hdeg : I.degree ≠ 0 := by
      intro h
      exact hI ((Finsupp.degree_eq_zero_iff I).mp h)
    have h2 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ ρ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I).trans (pow_le_of_le_one hρ0 hρ1.le hdeg)
    calc ‖coeff I (f - C (constantCoeff f))‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ c * ρ :=
          mul_le_mul h1 h2 (norm_nonneg _) hc
      _ = ρ * c := mul_comm _ _

noncomputable def evalRingHom {R : Type*} [Ring R] (t : R →+* MvPowerSeries σ Q) (ht : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t x))
    (a : σ → Q) (ha : ∀ m, ‖a m‖ < 1) : R →+* Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum a (t x)
  map_one' := by simp only [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (ht x) (ht y)
  map_zero' := by simp only [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (ht x) (ht y)

lemma evalRingHom_apply {R : Type*} [Ring R] (t : R →+* MvPowerSeries σ Q) (ht : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t x))
    (a : σ → Q) (ha : ∀ m, ‖a m‖ < 1) (x : R) : evalRingHom t ht a ha x = Desingularization.NonarchimedeanAnalysis.evalTsum a (t x) := rfl

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma taylor_eq_C_of_mem_perfectField [Fact p.Prime] [CharP P p] (T : TangentSetting p η n n' j) (x : P) (hx : x ∈ T.P₀) :
    T.taylor ⟨x, T.le₂ (T.le₁ hx)⟩ = C x := by
  have : CharP (MvPowerSeries (Fin n ⊕ Fin n') P) p := charP_mvPowerSeries _
  have claim : ∀ N (x : P) (hx : x ∈ T.P₀), CoeffVanishOnBox (p ^ N) (T.taylor ⟨x, T.le₂ (T.le₁ hx)⟩ - C x) := by
    intro N
    induction N with
    | zero =>
      intro x hx I hI
      have hI0 : I = 0 := by
        ext m
        have := hI m
        simp only [pow_zero] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hI0, coeff_zero_eq_constantCoeff_apply, map_sub, T.constantCoeff_taylor, constantCoeff_C]
      exact sub_self _
    | succ N ih =>
      intro x hx
      obtain ⟨y, hy, hyx⟩ := T.P₀_perf x hx
      subst hyx
      have hpow : (⟨y ^ p, T.le₂ (T.le₁ hx)⟩ : T.KK) = ⟨y, T.le₂ (T.le₁ hy)⟩ ^ p :=
        Subtype.ext (by simp)
      rw [hpow, map_pow, map_pow, ← sub_pow_char]
      exact (ih y hy).pow_char
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  exact sub_eq_zero.mp (eq_zero_of_forall_coeffVanishOnBox_pow hp1 (fun N => claim N x hx))

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries
