import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LinearSolutionHigherOrder
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasOrthogonalTaylorCharts (p : ℕ) (v : Valuation K ℝ≥0) (n : ℕ) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → K) (T : K →ₐ[k] MvPowerSeries (Fin n) K),
    (∀ g, constantCoeff (T g) = g) ∧ (∀ i, T (τ i) = C (τ i) + X i) ∧ (∀ i, τ i ≠ 0) ∧
    IsAlmostOrthogonalPBasis v p τ c ∧
    ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

theorem hasOrthogonalTaylorCharts_of_isSeparatingTranscendenceBasis {p : ℕ} [Fact p.Prime] (hO : ExistsAlmostOrthogonalPBasis k p) (hT : ExistsTaylorMapWithHasseBound k p) (v : Valuation K ℝ≥0)
    (hK : Algebra.EssFiniteType k K) (hth : HasBoundedDerivations k v) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingTranscendenceBasis k t) : HasOrthogonalTaylorCharts (k := k) p v n := by
  intro c hc
  obtain ⟨n', τ, hopb, hsep⟩ := hO K v hK hth c hc
  obtain rfl := card_eq_of_isSeparatingTranscendenceBasis hsep ht
  obtain ⟨T, hT0, hT1, hTb⟩ := hT K n' τ hsep
  exact ⟨τ, T, hT0, hT1, fun i => hsep.1.ne_zero i, hopb, hTb v c hc.le hopb⟩

lemma hasTaylorCharts_of_hasOrthogonalTaylorCharts {p : ℕ} {v : Valuation K ℝ≥0} {n : ℕ} (h : HasOrthogonalTaylorCharts (k := k) p v n) :
    HasTaylorCharts (k := k) p v n := fun c hc => by
  obtain ⟨τ, T, h0, h1, h2, hopb, hb⟩ := h c hc
  exact ⟨τ, T, h0, h1, h2, fun g => by obtain ⟨a, ha, -⟩ := hopb.2 g; exact ⟨a, ha⟩, hb⟩

lemma exists_one_lt_pow_six_mul_lt_one {d : ℝ} (hd : d < 1) (hd0 : 0 ≤ d) : ∃ s : ℝ, 1 < s ∧ s ^ 6 * d < 1 := by
  by_contra h
  push Not at h
  have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.le_of_forall_one_lt_le_pow_mul (k := 6) hd0 fun s hs => h s hs
  linarith

lemma PolydiscBound.mono {F P : Type u} [NormedField P] {η Q : F → P} {d d' : ℝ} (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (hdd : d ≤ d') :
    Desingularization.NonarchimedeanAnalysis.DistLE η Q d' := fun x => (h x).trans (mul_le_mul_of_nonneg_right hdd (norm_nonneg _))

theorem exists_inDisc_apply_eq_evalAt_of_near {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP P p] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P)
    (hη : ∀ g, ‖η g‖ = v g) {n : ℕ} (hch : HasOrthogonalTaylorCharts (k := k) p v n)
    (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (Q : K →ₐ[k] P)
    (hQ : Desingularization.NonarchimedeanAnalysis.DistLtOne (⇑η) (⇑Q)) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨d, hd1, hQd⟩ := hQ
  have hd0 : 0 ≤ d := by
    have := hQd 1; simp only [map_one, sub_self, norm_zero, norm_one, mul_one] at this; exact this
  obtain ⟨s, hs1, hs6⟩ := exists_one_lt_pow_six_mul_lt_one hd1 hd0
  have hs0 : 0 ≤ s := by linarith
  set c : ℝ≥0 := ⟨s, hs0⟩
  obtain ⟨τ, T, hT0, hT1, hτ0, hopb, hTb⟩ := hch c (by show (1 : ℝ) < s; exact hs1)
  set Θc := rescaledTaylorMap η T τ
  have hΘcc : ∀ g, constantCoeff (Θc g) = η g := constantCoeff_rescaledTaylorMap hT0
  have hne : ∀ i, η (τ i) ≠ 0 := fun i h => by
    have := hη (τ i); rw [h, norm_zero] at this
    exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
  set D : Fin n → MvPowerSeries (Fin n) P := fun i => (η (τ i))⁻¹ • (Φ (τ i) - C (η (τ i)))
  have hD0 : ∀ i, constantCoeff (D i) = 0 := fun i => by
    simp only [D, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΦ.const, sub_self, mul_zero]
  have hD1 : ∀ i J, ‖coeff J (D i)‖ ≤ 1 := by
    intro i J
    by_cases hJ : J = 0
    · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, hD0]; simp
    · simp only [D, coeff_smul, map_sub, coeff_C, if_neg hJ, sub_zero, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 (hne i)), mul_one]
      exact hΦ.contr _ J
  have hΦτ : ∀ i, Φ (τ i) = C (η (τ i)) + η (τ i) • D i := fun i => by
    simp only [D, smul_smul, mul_inv_cancel₀ (hne i), one_smul]; ring
  have hsD := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hD0
  have hU : Φ = ((MvPowerSeries.substAlgHom hsD).restrictScalars k).comp Θc :=
    algHom_ext_of_constantCoeff_eq (p := p) Φ _ τ (fun g => by obtain ⟨a, ha, -⟩ := hopb.2 g; exact ⟨a, ha⟩)
      (fun g => by simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          MvPowerSeries.substAlgHom_apply, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, hΘcc, hΦ.const])
      (fun i => by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          MvPowerSeries.substAlgHom_apply, Θc, rescaledTaylorMap_apply_basisElement hT0 hT1, subst_add hsD, subst_C, subst_smul hsD,
          subst_X hsD, hΦτ])
  have hΦD : ∀ g, Φ g = subst D (Θc g) := fun g => by
    have := congrArg (fun F : K →ₐ[k] MvPowerSeries (Fin n) P => F g) hU
    simpa using this
  set L : Matrix (Fin n) (Fin n) P := fun i l => coeff (Finsupp.single l 1) (D i)
  have hgenM : ∀ m, ∃ F : MvPowerSeries (Fin n) P, constantCoeff F = 0 ∧
      (∀ j, ‖coeff (Finsupp.single j 1) F‖ ≤ s ^ 3) ∧
      ∀ l, ∑ j, coeff (Finsupp.single j 1) F * L j l = if m = l then 1 else 0 := by
    intro m
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen 1 m s hs1
    set F := ∑ t, as t • Θc (hs t)
    have hsub : subst D F = ∑ t, as t • Φ (hs t) := by
      rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul hD0]; simp only [hΦD]
    have hF0 : constantCoeff F = 0 := by
      have := hco 0 (fun i => by simp; omega)
      rw [← hsub, coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_X] at this
      exact this
    refine ⟨F, hF0, fun j => ?_, fun l => ?_⟩
    · rw [map_sum]
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun t _ => ?_
      rw [coeff_smul, norm_mul]
      have hb := norm_coeff_rescaledTaylorMap_le (η := η) (T := T) (τ := τ) hη hTb (hs t) (Finsupp.single j 1)
      rw [Finsupp.degree_single, pow_one] at hb
      calc ‖as t‖ * ‖coeff (Finsupp.single j 1) (Θc (hs t))‖ ≤ ‖as t‖ * (s ^ 2 * v (hs t)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = s ^ 2 * (‖as t‖ * v (hs t)) := by ring
        _ ≤ s ^ 2 * s := by rw [← hη]; exact mul_le_mul_of_nonneg_left (hcost t) (by positivity)
        _ = s ^ 3 := by ring
    · have := hco (Finsupp.single l 1) (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_one_single hp2 l)
      rw [← hsub, coeff_single_subst_eq_sum hD0 hF0 l, coeff_X] at this
      rw [this]
      by_cases h : m = l
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  choose F hF0 hFb hFL using hgenM
  set M : Matrix (Fin n) (Fin n) P := fun m j => coeff (Finsupp.single j 1) (F m)
  have hML : M * L = 1 := by
    ext m l; rw [Matrix.mul_apply, Matrix.one_apply]; exact hFL m l
  have hLM : L * M = 1 := mul_eq_one_comm.1 hML
  set y : Fin n → P := fun i => (η (τ i))⁻¹ * (Q (τ i) - η (τ i))
  have hy : ∀ i, ‖y i‖ ≤ d := fun i => by
    simp only [y, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 (hne i)), mul_comm]
    exact hQd (τ i)
  set H : Fin n → MvPowerSeries (Fin n) P := fun j => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart D L j
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (D m) = L m l := fun _ _ => rfl
  have hH2 : ∀ j (J : Fin n →₀ ℕ), J.degree < 2 → coeff J (H j) = 0 := by
    intro j J hJ
    by_cases hJ0 : J = 0
    · subst hJ0; rw [coeff_zero_eq_constantCoeff_apply]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_nonlinearPart hD0 hE1 j
    · exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_nonlinearPart_of_degree_lt_two hD0 hE1 j J hJ0 hJ
  have hH1 : ∀ j J, ‖coeff J (H j)‖ ≤ 1 := by
    intro j J
    by_cases hJ : J.degree < 2
    · rw [hH2 j J hJ, norm_zero]; exact zero_le_one
    · have : coeff J (H j) = coeff J (D j) := by
        simp only [H, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart, map_sub, map_sum, coeff_smul, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_X_of_two_le_degree (K := J) (by omega),
          smul_zero, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [this]; exact hD1 j J
  set β : ℝ := s ^ 3
  have hβ : 1 ≤ β := one_le_pow₀ hs1.le
  have hββ : β * β * d < 1 := by
    have : β * β = s ^ 6 := by simp only [β]; ring
    rw [this]; exact hs6
  obtain ⟨a, ha, hfix⟩ := exists_solution_linear_sub_higherOrder H hH2 hH1 M hβ (fun i j => hFb i j) y hd0 hy hββ
  have hβd1 : β * d < 1 := lt_of_le_of_lt (by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hβ) hββ
  have hInD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => lt_of_le_of_lt (ha m) hβd1
  have hDb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D i) := fun i => ⟨1, hD1 i⟩
  have hHb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H i) := fun i => ⟨1, hH1 i⟩
  have hDa : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (D i) = y i := by
    intro i
    have e : D i = ∑ l, L i l • X l + H i := by simp [H, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart]
    have hlinb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ l, L i l • (X l : MvPowerSeries (Fin n) P)) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hInD hlinb (hHb i), evalAt_sum_smul hInD _ _ (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have : ∑ l, L i l * a l = ∑ l, L i l * ∑ j, M l j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)) :=
      Finset.sum_congr rfl fun l _ => by rw [← hfix l]
    rw [this]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have hLMij : ∀ j, ∑ l, L i l * M l j = (L * M) i j := fun j => (Matrix.mul_apply).symm
    simp only [hLMij, hLM, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  set Q' := evalAtPolydisc Φ (isBdd_of_isVirtualCoordinates hΦ) a hInD
  have hQτ : ∀ i, Q (τ i) = Q' (τ i) := by
    intro i
    rw [evalAtPolydisc_apply, hΦτ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hInD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hDb i)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, smul_eq_C_mul,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hInD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hDb i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hDa]
    simp only [y]
    rw [← mul_assoc, mul_inv_cancel₀ (hne i), one_mul]; ring
  have hQ' : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q') (β * d) :=
    dLe_evalAtPolydisc hΦ hInD (by positivity) hβd1.le ha
  have hmax : max d (β * d) = β * d := max_eq_right (le_mul_of_one_le_left hd0 hβ)
  have hc1 : (1 : ℝ≥0) ≤ c := by show (1 : ℝ) ≤ s; exact hs1.le
  have hEq := algHom_eq_of_near_of_apply_basis_eq v η hη τ hc1 hopb Q Q' (d := β * d) (by positivity)
    (by
      show β * d * s < 1
      calc β * d * s = s ^ 4 * d := by simp only [β]; ring
        _ ≤ s ^ 6 * d := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs1.le (by norm_num)) hd0
        _ < 1 := hs6)
    (PolydiscBound.mono hQd (le_mul_of_one_le_left hd0 hβ)) hQ' hQτ
  exact ⟨a, hInD, fun h => by rw [hEq]; rfl⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
