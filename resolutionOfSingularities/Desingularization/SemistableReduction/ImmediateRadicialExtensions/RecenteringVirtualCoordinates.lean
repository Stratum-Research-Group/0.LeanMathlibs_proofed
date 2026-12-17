import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Recentering
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [CompleteSpace P] in
lemma norm_apply_eq_of_near {η Q : K → P} {d : ℝ} (hd : d < 1) (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (x : K) :
    ‖Q x‖ = ‖η x‖ := by
  refine le_antisymm (norm_apply_le_of_dLe hd h x) ?_
  by_contra hlt
  push Not at hlt
  have h1 := IsUltrametricDist.norm_add_le_max (η x - Q x) (Q x)
  rw [sub_add_cancel] at h1
  have h2 : ‖η x - Q x‖ ≤ d * ‖η x‖ := by rw [norm_sub_rev]; exact h x
  rcases le_max_iff.1 h1 with h3 | h3
  · have hx : 0 < ‖η x‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    nlinarith
  · linarith

lemma exists_one_lt_pow_le {c : ℝ} (hc : 1 < c) (D : ℕ) : ∃ c₁ : ℝ, 1 < c₁ ∧ c₁ ^ D ≤ c := by
  by_contra h
  push Not at h
  have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.le_of_forall_one_lt_le_pow_mul (k := D) zero_le_one fun s hs => by rw [mul_one]; exact (h s hs).le
  linarith

theorem isVC_recentre {p : ℕ} [hp : Fact p.Prime] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P)
    (hη : ∀ g, ‖η g‖ = v g) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (evalAtPolydisc Φ (isBdd_of_isVirtualCoordinates hΦ) a ha) (recentre Φ (isBdd_of_isVirtualCoordinates hΦ) a ha) := by
  classical
  have hb := isBdd_of_isVirtualCoordinates hΦ
  set Φ' := recentre Φ hb a ha
  set Q := evalAtPolydisc Φ hb a ha
  obtain ⟨ρ, h0, h1, hτ, hρa⟩ := exists_radius_lt_one_adm_of_inDisc ha
  have hQn : ∀ x, ‖Q x‖ = ‖η x‖ := norm_apply_eq_of_near h1 (dLe_evalAtPolydisc hΦ ha h0 h1.le hρa)
  have hin0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin n → P) := fun m => by simp
  refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
  · show constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)
    rw [← evalAt_zero_eq_constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha (hb h)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hin0 (hb h)]
    simp
  · rw [hQn]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha (hb h)) I).trans ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst ha (hb h)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΦ.contr h)
  · set D := n * p ^ N
    obtain ⟨c₁, hc₁, hc₁D⟩ := exists_one_lt_pow_le hc D
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by linarith : (0:ℝ) < c₁)) h1
    set N' := m₀ + D
    set δ := c₁ * ρ ^ m₀
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ < 1 := by
      have := mul_lt_mul_of_pos_left hm₀ (by linarith : (0:ℝ) < c₁)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have hgen := fun i => hΦ.gen N' i c₁ hc₁
    choose r hs as hcost hco using hgen
    set Y : Fin n → MvPowerSeries (Fin n) P := fun i =>
      (∑ s, as i s • Φ' (hs i s)) + (-(a i)) • Φ' 1
    have hsumB : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, as i s • Φ (hs i s)) := fun i =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hb _)
    have hE : ∀ i, Y i - X i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 (hsumB i) (by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul (-1 : P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin n) i)),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, comp_sum_smul hτ h0 h1 _ _ (fun s => hb _)]
      simp only [Y, Φ', recentre_apply, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
      rw [smul_eq_C_mul, mul_one, map_neg, map_neg, map_one]
      ring
    have hR : ∀ i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ c₁ (p ^ N') ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i J
      by_cases hJ : ∀ m', J m' < p ^ N'
      · have := hco i J hJ
        rw [map_add, this, coeff_C_mul, neg_one_mul, add_neg_cancel, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i', hi'⟩ := hJ
        have : p ^ N' - J.degree = 0 := by have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_le_degree (n := n) J i'; omega
        rw [this, pow_zero, mul_one, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by linarith) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (norm_nonneg _)).trans (hcost i s)
        · rw [coeff_C_mul, coeff_X]; split_ifs <;> simp <;> linarith
    have hWeightedCoeffBound : ∀ K, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K → ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) δ 1 K := by
      intro K hK i K' hK'
      rw [hE i, one_pow, mul_one]
      have hfil := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ h0 h1.le (by linarith) (hR i) K'
      refine hfil.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le ?_) (by linarith))
      have := degree_le_of_mem_box (hK.of_le hK')
      have : N' ≤ p ^ N' := (Nat.lt_pow_self hp.out.one_lt).le
      omega
    obtain ⟨σ, hσ, hEq⟩ := exists_X_eq_sum_smul_prod_pow_of_near (p := p) (N := N) hp.out.one_lt.le Y hδ0 hδ1 hWeightedCoeffBound m
    have hY1 : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N c₁ (Y i) := by
      intro i
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.add ⟨r i, hs i, as i, fun s => by rw [← hη]; exact hcost i s, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _⟩ ?_
      refine (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator N (-(a i)) 1).mono ?_
      rw [map_one, NNReal.coe_one, mul_one, norm_neg]
      exact (ha i).le.trans hc₁.le
    have hone : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N 1 (1 : MvPowerSeries (Fin n) P) := by
      have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator (v := v) (Θ := Φ') (p := p) N 1 1
      simpa using this
    have hpow : ∀ i (e : ℕ), Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ e) (Y i ^ e) := by
      intro i e
      induction e with
      | zero => simpa using hone
      | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul (by positivity) (by linarith) (hY1 i)
    have hprod : ∀ (J : Fin n →₀ ℕ) (s : Finset (Fin n)),
        Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ (∑ i ∈ s, J i)) (∏ i ∈ s, Y i ^ J i) := by
      intro J s
      induction s using Finset.induction_on with
      | empty => simpa using hone
      | insert t s ht ih =>
        rw [Finset.prod_insert ht, Finset.sum_insert ht, pow_add]
        exact (hpow t (J t)).mul (by positivity) (by positivity) ih
    have hZ : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ D) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.sum _ fun J _ => ?_
      have h1' := (hprod J.1 Finset.univ).smul (σ J)
      refine h1'.mono ?_
      rw [← Finsupp.degree_eq_sum]
      calc ‖σ J‖ * c₁ ^ J.1.degree ≤ 1 * c₁ ^ D :=
            mul_le_mul (hσ J) (pow_le_pow_right₀ hc₁.le (degree_le_of_mem_box ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents J.1).1 J.2)))
              (by positivity) zero_le_one
        _ = c₁ ^ D := one_mul _
    obtain ⟨r', h', a', hcost', hEq'⟩ := hZ.congr hEq
    refine ⟨r', h', a', fun s => ?_, fun I hI => (hEq' I hI).symm⟩
    rw [hQn, hη]
    exact (hcost' s).trans hc₁D

end Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
