import Desingularization.CompleteValuedFields.CoeffBoundFiniteDimensional
namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

universe u

theorem finiteSeparableCommonZeros : FiniteSeparableCommonZeros.{u} := by
  intro E P _ _ _ _ _ _ _ j f c hc hf hJ
  classical
  set fP : Fin j → MvPowerSeries (Fin j) P := fun i => MvPowerSeries.map (algebraMap E P) (f i)
    with hfP
  obtain ⟨M, hM1, hMb⟩ := exists_one_le_coeff_bound f hf
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hNf : NewtonHypotheses fP M c :=
    { restr := fun i => isRestricted_map (hf i)
      M1 := hM1
      bd := fun i I => by simp only [fP]; rw [norm_coeff_map_algebraMap]; exact hMb i I
      c0 := hc
      jac := fun a ha => by
        have := hJ a ha
        convert this using 3
        ext i m
        simp only [jacobianMatrixAt, fP, Matrix.of_apply, formalPartialDeriv_map] }
  have hcM : c ≤ M ^ j := by
    have h0 : ∀ m : Fin j, ‖(0 : Fin j → P) m‖ ≤ 1 := fun m => by simp
    have := norm_det_le_pow (jacobianMatrixAt fP 0) hM1 (hNf.norm_jacobianMatrixAt_le 0 h0)
    rw [Fintype.card_fin] at this
    exact (hNf.jac 0 h0).trans this
  set L := M ^ j / c with hL
  set ε := c ^ 2 / (4 * M ^ (2 * j + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hMj : 0 < M ^ j := pow_pos hM0 j
  have hLε : L * ε = c / (4 * M ^ (j + 1)) := by
    rw [hL, hεdef]; field_simp; ring
  have hq : M * L ^ 2 * ε = 1 / 4 := by
    rw [hL, hεdef]; field_simp; ring
  have hLε1 : L * ε ≤ 1 := by
    rw [hLε, div_le_one (by positivity)]
    have : M ^ j ≤ M ^ (j + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ j)
    nlinarith
  have hεM : ε * M ^ j < c := by
    have e : ε * M ^ j = c * (c / M ^ j) / (4 * M) := by
      rw [hεdef]; field_simp; ring
    rw [e, div_lt_iff₀ (by positivity)]
    have : c / M ^ j ≤ 1 := (div_le_one hMj).2 hcM
    nlinarith
  choose g hg using fun i => exists_mvPolynomial_coeff_approx (f i) (hf i) hε
  set gP : Fin j → MvPowerSeries (Fin j) P :=
    fun i => MvPowerSeries.map (algebraMap E P) ((g i : MvPowerSeries (Fin j) E)) with hgP
  have hcg : ∀ i I, ‖coeff I (gP i)‖ ≤ ‖coeff I (f i)‖ := by
    intro i I; simp only [gP]; rw [norm_coeff_map_algebraMap, MvPolynomial.coeff_coe]; exact (hg i I).1
  have hgR : ∀ i, IsRestricted (gP i) := by
    intro i ε' hε'
    refine (hf i ε' hε').subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    exact hI.trans (hcg i I)
  have hdiff : ∀ i I, ‖coeff I (gP i - fP i)‖ ≤ ε := by
    intro i I
    simp only [gP, fP, map_sub, coeff_map, MvPolynomial.coeff_coe]
    rw [← map_sub, norm_algebraMap', norm_sub_rev]; exact (hg i I).2.le
  have hvdiff : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i,
      ‖evalTsum a (gP i) - evalTsum a (fP i)‖ ≤ ε := by
    intro a ha i
    rw [← evalTsum_sub (hgR i) (hNf.restr i) a ha]
    exact norm_evalTsum_le hε.le (hdiff i) a ha
  have hjdiff : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i m,
      ‖jacobianMatrixAt gP a i m - jacobianMatrixAt fP a i m‖ ≤ ε := by
    intro a ha i m
    simp only [jacobianMatrixAt, Matrix.of_apply]
    rw [← evalTsum_sub (isRestricted_formalPartialDeriv (hgR i) m) (isRestricted_formalPartialDeriv (hNf.restr i) m) a ha, ← formalPartialDeriv_sub]
    exact norm_evalTsum_le hε.le (fun I => (norm_coeff_formalPartialDeriv_le m _ I).trans (hdiff i _)) a ha
  have hjg : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → ∀ i m, ‖jacobianMatrixAt gP a i m‖ ≤ M := by
    intro a ha i m
    exact norm_evalTsum_le hM0.le
      (fun I => (norm_coeff_formalPartialDeriv_le m _ I).trans ((hcg i _).trans (hMb i _))) a ha
  have hNg : NewtonHypotheses gP M c :=
    { restr := hgR
      M1 := hM1
      bd := fun i I => (hcg i I).trans (hMb i I)
      c0 := hc
      jac := fun a ha => by
        have h1 := hNf.jac a ha
        have h2 := norm_det_sub_le (jacobianMatrixAt gP a) (jacobianMatrixAt fP a) hM1 hε.le (hjg a ha)
          (hNf.norm_jacobianMatrixAt_le a ha) (hjdiff a ha)
        rw [Fintype.card_fin] at h2
        have h3 : ‖(jacobianMatrixAt fP a).det‖ ≤ max ‖(jacobianMatrixAt gP a).det‖ ‖(jacobianMatrixAt fP a).det - (jacobianMatrixAt gP a).det‖ := by
          have e : (jacobianMatrixAt fP a).det = (jacobianMatrixAt gP a).det + ((jacobianMatrixAt fP a).det - (jacobianMatrixAt gP a).det) := by ring
          conv_lhs => rw [e]
          exact IsUltrametricDist.norm_add_le_max _ _
        rw [norm_sub_rev] at h3
        rcases le_max_iff.1 h3 with h4 | h4
        · exact h1.trans h4
        · linarith }
  have hval_g : ∀ a i, evalTsum a (gP i) = MvPolynomial.aeval a (g i) := fun a i => evalTsum_map_coe_eq_aeval _ _
  have hjac_g : ∀ a, jacobianMatrixAt gP a = Matrix.of fun i m => MvPolynomial.aeval a
      (MvPolynomial.pderiv m (g i)) := by
    intro a; ext i m
    simp only [jacobianMatrixAt, Matrix.of_apply, gP, formalPartialDeriv_map, formalPartialDeriv_coe, evalTsum_map_coe_eq_aeval]
  obtain ⟨hZgfin, hZgsep⟩ := setOf_smooth_zeros_finite_and_isSeparable g (P := P)
  have hML : 0 ≤ M * L := by positivity
  have uniq : ∀ a b : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ m, ‖b m‖ ≤ 1) →
      (∀ i, evalTsum a (fP i) = 0) → (∀ i, evalTsum b (fP i) = 0) →
      (∀ m, ‖b m - a m‖ ≤ L * ε) → a = b := by
    intro a b ha hb hza hzb hab
    refine hNf.eq_of_valueVectorAt_eq_zero a b ha hb (funext hza) (funext hzb) fun m => ?_
    calc ‖b m - a m‖ * (M * L) ≤ L * ε * (M * L) := mul_le_mul_of_nonneg_right (hab m) hML
      _ = M * L ^ 2 * ε := by ring
      _ < 1 := by rw [hq]; norm_num
  have hsub : ∀ (x y z : P) (r : ℝ), ‖x - y‖ ≤ r → ‖y - z‖ ≤ r → ‖x - z‖ ≤ r := by
    intro x y z r h1 h2
    have e : x - z = (x - y) + (y - z) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have partner : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ i, evalTsum a (fP i) = 0) →
      ∃ a' : Fin j → P, (∀ m, ‖a' m‖ ≤ 1) ∧ valueVectorAt gP a' = 0 ∧ ∀ m, ‖a' m - a m‖ ≤ L * ε := by
    intro a ha hz
    obtain ⟨b, hb1, -, hb0, hbd⟩ := hNg.exists_valueVectorAt_eq_zero_near ⊤ (by simp) (fun _ _ => trivial) a ha
      (fun _ => trivial) hε.le (fun i => by have := hvdiff a ha i; rwa [hz i, sub_zero] at this)
      hLε1 (by rw [hq]; norm_num)
    exact ⟨b, hb1, hb0, hbd⟩
  have inZg : ∀ a' : Fin j → P, (∀ m, ‖a' m‖ ≤ 1) → valueVectorAt gP a' = 0 →
      (∀ i, MvPolynomial.aeval a' (g i) = 0) ∧
        (Matrix.of fun i m => MvPolynomial.aeval a' (MvPolynomial.pderiv m (g i))).det ≠ 0 := by
    intro a' ha' hv
    refine ⟨fun i => ?_, ?_⟩
    · rw [← hval_g]; exact congrFun hv i
    · rw [← hjac_g]; intro h0
      have := hNg.jac a' ha'; rw [h0, norm_zero] at this; linarith
  refine ⟨?_, ?_⟩
  · let Zf := {a : Fin j → P | (∀ m, ‖a m‖ ≤ 1) ∧
      ∀ i, evalTsum a (MvPowerSeries.map (algebraMap E P) (f i)) = 0}
    let Zg := {a : Fin j → P | (∀ i, MvPolynomial.aeval a (g i) = 0) ∧
      (Matrix.of fun i m => MvPolynomial.aeval a (MvPolynomial.pderiv m (g i))).det ≠ 0}
    have hp : ∀ a : Zf, ∃ a' : Zg, ∀ m, ‖(a' : Fin j → P) m - (a : Fin j → P) m‖ ≤ L * ε := by
      intro a
      obtain ⟨a', h1, h2, h3⟩ := partner a.1 a.2.1 a.2.2
      exact ⟨⟨a', inZg a' h1 h2⟩, h3⟩
    choose Φ hΦ using hp
    have hinj : Function.Injective Φ := by
      intro a b hab
      apply Subtype.ext
      apply uniq a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2
      intro m
      have h1 := hΦ a m
      have h2 := hΦ b m
      rw [hab] at h1
      exact hsub _ _ _ _ (by rw [norm_sub_rev]; exact h2) h1
    haveI : Finite Zg := hZgfin.to_subtype
    haveI : Finite Zf := Finite.of_injective Φ hinj
    exact Set.toFinite Zf
  · intro a ha hz m
    obtain ⟨a', h1, h2, h3⟩ := partner a ha hz
    have hZ := inZg a' h1 h2
    have hsep' := hZgsep a' hZ.1 hZ.2
    let K := IntermediateField.adjoin E (Set.range a')
    haveI : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨k, rfl⟩; exact (hsep' k).isIntegral)
    haveI : Algebra.IsSeparable E K :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by
        rintro _ ⟨k, rfl⟩; exact hsep' k)
    have hKc : IsClosed (K.toSubfield : Set P) := isClosed_of_finiteDimensional K
    have hFS : ∀ i I, coeff I (fP i) ∈ K.toSubfield := by
      intro i I; simp only [fP, coeff_map]; exact K.algebraMap_mem _
    have ha'S : ∀ k, a' k ∈ K.toSubfield := fun k =>
      IntermediateField.subset_adjoin E _ ⟨k, rfl⟩
    have hv' : ∀ i, ‖valueVectorAt fP a' i‖ ≤ ε := by
      intro i
      have := hvdiff a' h1 i
      rw [hval_g, hZ.1 i, zero_sub, norm_neg] at this
      exact this
    obtain ⟨b, hb1, hbS, hb0, hbd⟩ := hNf.exists_valueVectorAt_eq_zero_near K.toSubfield hKc hFS a' h1 ha'S hε.le hv'
      hLε1 (by rw [hq]; norm_num)
    have hab : a = b := uniq a b ha hb1 hz (fun i => congrFun hb0 i) fun k =>
      hsub _ _ _ _ (hbd k) (h3 k)
    have hbm : b m ∈ K := hbS m
    have hmem : a m ∈ K := by rw [congrFun hab m]; exact hbm
    have := Algebra.IsSeparable.isSeparable E (⟨a m, hmem⟩ : K)
    have e : a m = algebraMap K P ⟨a m, hmem⟩ := rfl
    rw [e, IsSeparable, minpoly.algebraMap_eq (algebraMap K P).injective]
    exact this

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
