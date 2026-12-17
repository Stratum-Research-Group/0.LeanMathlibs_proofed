import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Recentering
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [CompleteSpace P] in
lemma norm_eq_of_le {η Q : K → P} {d : ℝ} (hd : d < 1) (h : IsDegreeLe η Q d) (x : K) :
    ‖Q x‖ = ‖η x‖ := by
  refine le_antisymm (norm_le_of_dominates hd h x) ?_
  by_contra hlt; push Not at hlt
  have h1 := IsUltrametricDist.norm_add_le_max (η x - Q x) (Q x)
  rw [sub_add_cancel] at h1
  have h2 : ‖η x - Q x‖ ≤ d * ‖η x‖ := by rw [norm_sub_rev]; exact h x
  rcases le_max_iff.1 h1 with h3 | h3
  · have hx : 0 < ‖η x‖ := lt_of_le_of_lt (_root_.norm_nonneg _) hlt
    nlinarith
  · linarith

lemma exists_pow_le {c : ℝ} (hc : 1 < c) (D : ℕ) : ∃ c₁ : ℝ, 1 < c₁ ∧ c₁ ^ D ≤ c := by
  by_contra h
  push Not at h
  have := le_of_forall_gt_one (k := D) zero_le_one fun s hs => by rw [mul_one]; exact (h s hs).le
  linarith

theorem recenter_coeff {p : ℕ} [hp : Fact p.Prime] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P)
    (hη : ∀ g, ‖η g‖ = v g) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : IsValuationCompatible p η Φ)
    (a : Fin n → P) (ha : GlobalFrames.IsInDomain a) :
    IsValuationCompatible p (evalQuotient Φ (hasBoundedCoeffs_of_center hΦ) a ha) (recenter Φ (hasBoundedCoeffs_of_center hΦ) a ha) := by
  classical
  have hb := hasBoundedCoeffs_of_center hΦ
  set Φ' := recenter Φ hb a ha
  set Q := evalQuotient Φ hb a ha
  obtain ⟨ρ, h0, h1, hτ, hρa⟩ := isAdmissible_of_mem ha
  have hQn : ∀ x, ‖Q x‖ = ‖η x‖ := norm_eq_of_le h1 (evalQuotient_near hΦ ha h0 h1.le hρa)
  have hin0 : GlobalFrames.IsInDomain (0 : Fin n → P) := fun m => by simp
  refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
  · show constantCoeff (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (Φ h)) = evalAt a (Φ h)
    rw [← evalAt_zero (isBounded_recenter ha (hb h)), evalAt_recenter ha hin0 (hb h)]
    simp
  · rw [hQn]
    refine (norm_coeff_le_supNorm (isBounded_recenter ha (hb h)) I).trans ?_
    rw [supNorm_recenter ha (hb h)]
    exact supNorm_le (_root_.norm_nonneg _) (hΦ.contr h)
  · set D := n * p ^ N
    obtain ⟨c₁, hc₁, hc₁D⟩ := exists_pow_le hc D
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
    have hsumB : ∀ i, IsBounded (∑ s, as i s • Φ (hs i s)) := fun i =>
      hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hb _)
    have hE : ∀ i, Y i - X i = GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i
      rw [comp_add hτ h0 h1 (hsumB i) (by simpa using hasBoundedCoeffs_smul (-1 : P) (hasBoundedCoeffs_X (σ := Fin n) i)),
        comp_C_mul, comp_X, sum_le_sum_of_termwise hτ h0 h1 _ _ (fun s => hb _)]
      simp only [Y, Φ', recenter_apply, map_one, comp_one, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
      rw [smul_eq_C_mul, mul_one, map_neg, map_neg, map_one]
      ring
    have hR : ∀ i, filtration ρ c₁ (p ^ N') ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i J
      by_cases hJ : ∀ m', J m' < p ^ N'
      · have := hco i J hJ
        rw [map_add, this, coeff_C_mul, neg_one_mul, add_neg_cancel, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i', hi'⟩ := hJ
        have : p ^ N' - J.degree = 0 := by have := le_degree (n := n) J i'; omega
        rw [this, pow_zero, mul_one, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine sum_le _ _ (by linarith) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (_root_.norm_nonneg _)).trans (hcost i s)
        · rw [coeff_C_mul, coeff_X]; split_ifs <;> simp <;> linarith
    have hWeightedBoxDiff : ∀ K, box p N K → ∀ i, WeightedBox (Y i - X i) δ 1 K := by
      intro K hK i K' hK'
      rw [hE i, one_pow, mul_one]
      have hfil := mem_filtration_comp hτ h0 h1.le (by linarith) (hR i) K'
      refine hfil.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le ?_) (by linarith))
      have := degree_le_of_bound (hK.of_le hK')
      have : N' ≤ p ^ N' := (Nat.lt_pow_self hp.out.one_lt).le
      omega
    obtain ⟨σ, hσ, hEq⟩ := span_perturbation_eq (p := p) (N := N) hp.out.one_lt.le Y hδ0 hδ1 hWeightedBoxDiff m
    have hY1 : ∀ i, Representation v Φ' p N c₁ (Y i) := by
      intro i
      refine Representation.add ⟨r i, hs i, as i, fun s => by rw [← hη]; exact hcost i s, BoxEquiv.refl _ _ _⟩ ?_
      refine (Representation.single N (-(a i)) 1).mono ?_
      rw [map_one, NNReal.coe_one, mul_one, norm_neg]
      exact (ha i).le.trans hc₁.le
    have hone : Representation v Φ' p N 1 (1 : MvPowerSeries (Fin n) P) := by
      have := Representation.single (v := v) (Θ := Φ') (p := p) N 1 1
      simpa using this
    have hpow : ∀ i (e : ℕ), Representation v Φ' p N (c₁ ^ e) (Y i ^ e) := by
      intro i e
      induction e with
      | zero => simpa using hone
      | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul (by positivity) (by linarith) (hY1 i)
    have hprod : ∀ (J : Fin n →₀ ℕ) (s : Finset (Fin n)),
        Representation v Φ' p N (c₁ ^ (∑ i ∈ s, J i)) (∏ i ∈ s, Y i ^ J i) := by
      intro J s
      induction s using Finset.induction_on with
      | empty => simpa using hone
      | insert t s ht ih =>
        rw [Finset.prod_insert ht, Finset.sum_insert ht, pow_add]
        exact (hpow t (J t)).mul (by positivity) (by positivity) ih
    have hZ : Representation v Φ' p N (c₁ ^ D) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
      refine Representation.sum _ fun J _ => ?_
      have h1' := (hprod J.1 Finset.univ).smul (σ J)
      refine h1'.mono ?_
      rw [← Finsupp.degree_eq_sum]
      calc ‖σ J‖ * c₁ ^ J.1.degree ≤ 1 * c₁ ^ D :=
            mul_le_mul (hσ J) (pow_le_pow_right₀ hc₁.le (degree_le_of_bound ((mem_box J.1).1 J.2)))
              (by positivity) zero_le_one
        _ = c₁ ^ D := one_mul _
    obtain ⟨r', h', a', hcost', hEq'⟩ := hZ.congr hEq
    refine ⟨r', h', a', fun s => ?_, fun I hI => (hEq' I hI).symm⟩
    rw [hQn, hη]
    exact (hcost' s).trans hc₁D

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
