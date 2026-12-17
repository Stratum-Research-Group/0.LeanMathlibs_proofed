import Desingularization.LogResolution.UniformizationStates.SeparatingBasisTaylorChart
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [Algebra k P] [CompleteSpace P] in
lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

lemma hasBoundedCoeffs_of_isVirtualCoordinates {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (h : K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨‖η h‖, hΦ.contr h⟩

noncomputable def evalFamily (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : K →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hb x) (hb y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hb x) (hb y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma evalFamily_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (h : K) : evalFamily Φ hb a ha h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) := rfl

lemma evalTsum_sum_smul {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {r : ℕ} (c : Fin r → P)
    (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) := by
  have key : ∀ s : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ s, c s • f s) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c t • f t) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hb1 ih.2⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha hb1 ih.2, ih.1, smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hf t), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  exact (key _).1

lemma distLE_evalFamily {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ m, ‖a m‖ ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑(evalFamily Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a ha)) ρ := by
  intro h
  rw [evalFamily_apply]
  have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ h
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) - η h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h - C (η h)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖η h‖ 1 (Φ h - C (η h)) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hΦ.const, constantCoeff_C, sub_self, norm_zero]
      positivity
    · have h0 : 1 - J.degree = 0 := by
        have := (Finsupp.degree_eq_zero_iff J).not.2 hJ
        omega
      rw [h0, pow_zero, mul_one, map_sub, coeff_C, if_neg hJ, sub_zero]
      exact hΦ.contr h J
  have hn := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1 hρ (norm_nonneg _) hfil
  rw [pow_one] at hn
  linarith [hn]

theorem eq_of_evalTsum_eq_of_isVirtualCoordinates {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) {a a' : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ g, Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ g) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Φ g)) : a = a' := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hra, hra'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha ha'
  funext m
  by_contra hne
  have hx : 0 < ‖a m - a' m‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖a m - a' m‖ ≤ 2 * ρ ^ p ^ N := by
    intro N
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen N m 2 (by norm_num)
    set W := ∑ s, as s • Φ (hs s) - X m
    have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, as s • Φ (hs s)) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ _)
    have hev : ∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
        Desingularization.NonarchimedeanAnalysis.evalTsum b W = ∑ s, as s * Desingularization.NonarchimedeanAnalysis.evalTsum b (Φ (hs s)) - b m := fun b hb => by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hsb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m),
        evalTsum_sum_smul hb _ _ (fun s => hasBoundedCoeffs_of_isVirtualCoordinates hΦ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 2 (p ^ N) W := by
      intro J
      by_cases hJ : ∀ i, J i < p ^ N
      · rw [map_sub, hco J hJ, sub_self, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i, hi⟩ := hJ
        have h0 : p ^ N - J.degree = 0 := by
          have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_le_degree (n := n) J i
          omega
        rw [h0, pow_zero, mul_one, map_sub]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by norm_num) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (norm_nonneg _)).trans (hcost s)
        · rw [coeff_X]
          split_ifs <;> norm_num
    have e : a m - a' m = Desingularization.NonarchimedeanAnalysis.evalTsum a' W - Desingularization.NonarchimedeanAnalysis.evalTsum a W := by
      rw [hev a ha, hev a' ha']
      simp only [h]
      ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra' (by norm_num) hfil
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra (by norm_num) hfil
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx (by norm_num : (0:ℝ) < 2)) hρ1
  have h1 := hbound N
  have h2 : ρ ^ p ^ N ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at hN
  linarith

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
