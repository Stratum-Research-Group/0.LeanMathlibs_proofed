import Desingularization.LogResolution.IsometricExtensions.IntegralVanishingSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter Topology

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_isRestricted_subst_eq_of_approx [CompleteSpace P] {hv : Fin m → MvPowerSeries (Fin m) P} (h : IsIntegralVanishingAtZero hv)
    (hc : ReductionsAlgIndependent hv) {x : MvPowerSeries (Fin m) P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, Desingularization.NonarchimedeanAnalysis.supNorm (x - MvPolynomial.aeval hv G) < ε) :
    ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = x := by
  classical
  choose G hG using fun n : ℕ => ha (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have bA : ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval hv (G n)) := fun n => by
    rw [← subst_coe]; exact h.hasBoundedCoeffs_subst (hasBoundedCoeffs_of_isRestricted (isRestricted_coe _))
  have hcd : ∀ n k I, n ≤ k → ‖(G k).coeff I - (G n).coeff I‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n k I hnk
    have e1 := norm_coeff_le_supNorm_subst h hc (G k - G n) I
    rw [MvPolynomial.coeff_sub] at e1
    refine e1.trans ?_
    rw [subst_coe, map_sub]
    have : MvPolynomial.aeval hv (G k) - MvPolynomial.aeval hv (G n) =
        (x - MvPolynomial.aeval hv (G n)) - (x - MvPolynomial.aeval hv (G k)) := by ring
    rw [this]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA k))).trans
      (max_le (hG n).le ((hG k).le.trans (Nat.one_div_le_one_div hnk)))
  have hcs : ∀ I, CauchySeq fun n => (G n).coeff I := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hcd N n I hn).trans_lt hN⟩
  choose c hc' using fun I => cauchySeq_tendsto_of_complete (hcs I)
  let f : MvPowerSeries (Fin m) P := fun I => c I
  have hfc : ∀ I, coeff I f = c I := fun I => rfl
  have hfn : ∀ n I, ‖c I - (G n).coeff I‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n I
    have ht : Tendsto (fun k => ‖(G k).coeff I - (G n).coeff I‖) atTop (𝓝 ‖c I - (G n).coeff I‖) :=
      ((hc' I).sub_const _).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun k hk => hcd n k I hk⟩)
  have hfr : Desingularization.NonarchimedeanAnalysis.IsRestricted f := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine (G N).support.finite_toSet.subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, hfc] at hI
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    have := hfn N I
    rw [h0, sub_zero] at this
    linarith
  refine ⟨f, hfr, ?_⟩
  ext J
  have key : ∀ n : ℕ, ‖coeff J (subst hv f - x)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hd : ∀ I, ‖coeff I (f - (G n : MvPowerSeries (Fin m) P))‖ ≤ 1 / ((n : ℝ) + 1) := fun I => by
      rw [map_sub, MvPolynomial.coeff_coe, hfc]; exact hfn n I
    have bd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f - (G n : MvPowerSeries (Fin m) P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le hd
    have e : subst hv f - x = subst hv (f - (G n : MvPowerSeries (Fin m) P)) -
        (x - MvPolynomial.aeval hv (G n)) := by
      rw [subst_sub h.hasSubst, subst_coe]; ring
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (h.hasBoundedCoeffs_subst bd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n))) J).trans ?_
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (h.hasBoundedCoeffs_subst bd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (bA n))).trans (max_le ?_ (hG n).le)
    exact (h.supNorm_subst_le bd).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) hd)
  have h0 : coeff J (subst hv f - x) = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
    linarith [key N]
  rwa [map_sub, sub_eq_zero] at h0

section
variable {τ : Fin m → MvPowerSeries (Fin m) P}

lemma constantCoeff_subst_of_constantCoeff_eq_zero (h0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin m) P) :
    constantCoeff (subst τ f) = constantCoeff f := by
  classical
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, ← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    tsum_eq_single 0 (fun I hI => ?_)]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_pos rfl, mul_one, coeff_zero_eq_constantCoeff_apply]
  · have hd : (0 : Fin m →₀ ℕ).degree < I.degree := by
      rw [map_zero]; exact Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I 0 hd, mul_zero]

lemma exists_eq_single_of_degree_eq_one {I : Fin m →₀ ℕ} (hI : I.degree = 1) : ∃ c, I = Finsupp.single c 1 := by
  classical
  have hne : I ≠ 0 := by rintro rfl; simp at hI
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
  have h1 : I c ≤ 1 := hI ▸ Finsupp.le_degree c I
  have h2 : I c = 1 := by have := Finsupp.mem_support_iff.1 hc; omega
  refine ⟨c, ?_⟩
  have hle : Finsupp.single c 1 ≤ I := by
    rw [Finsupp.single_le_iff]; omega
  have hdeg : (I - Finsupp.single c 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, hI, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hdeg
  exact le_antisymm hdeg hle

lemma monomialSubst_single_one (c : Fin m) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single c 1) = τ c := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma coeff_single_one_subst (h0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin m) P)
    (b : Fin m) : coeff (Finsupp.single b 1) (subst τ f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (τ c) := by
  classical
  have hinj : Function.Injective fun c : Fin m => Finsupp.single c (1 : ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, tsum_eq_sum (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun c _ d _ hcd => hinj hcd)]
    exact Finset.sum_congr rfl fun c _ => by rw [monomialSubst_single_one]
  · intro I hI
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, coeff_one, if_neg (by simp), mul_zero]
    · have hdeg : 1 < I.degree := by
        rcases Nat.lt_or_ge 1 I.degree with h | h
        · exact h
        · exfalso
          have : I.degree ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
          obtain ⟨c, rfl⟩ := exists_eq_single_of_degree_eq_one (by omega : I.degree = 1)
          exact hI (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I _ (by rw [Finsupp.degree_single]; exact hdeg), mul_zero]

lemma jacobianAtOrigin_subst (h0 : ∀ l, constantCoeff (τ l) = 0) (F : Fin m → MvPowerSeries (Fin m) P) :
    jacobianAtOrigin (fun a => subst τ (F a)) = jacobianAtOrigin F * jacobianAtOrigin τ := by
  unfold jacobianAtOrigin
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, coeff_single_one_subst h0]

lemma norm_jacobianAtOrigin_le_one (hτ : ∀ l, CoeffNormLeOne (τ l)) : ‖jacobianAtOrigin τ‖ ≤ 1 := by
  unfold jacobianAtOrigin
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : P)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 : ∏ i, ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)) (σ i) i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by simpa using hτ (σ i) _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion
