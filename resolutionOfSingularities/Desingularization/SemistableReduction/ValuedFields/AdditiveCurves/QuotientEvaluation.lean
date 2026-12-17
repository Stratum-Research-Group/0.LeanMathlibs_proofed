import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [Algebra k P] [CompleteSpace P] in
lemma norm_sub_le (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

lemma hasBoundedCoeffs_of_center {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : IsValuationCompatible p η Φ)
    (h : K) : IsBounded (Φ h) := ⟨‖η h‖, hΦ.contr h⟩

noncomputable def evalQuotient (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, IsBounded (Φ h)) (a : Fin n → P)
    (ha : GlobalFrames.IsInDomain a) : K →ₐ[k] P where
  toFun h := evalAt a (Φ h)
  map_one' := by rw [map_one, eval_one]
  map_mul' x y := by rw [map_mul, eval_mul ha (hb x) (hb y)]
  map_zero' := by rw [map_zero, eval_zero]
  map_add' x y := by rw [map_add, eval_add ha (hb x) (hb y)]
  commutes' c := by
    show evalAt a (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, eval_C]

lemma evalQuotient_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, IsBounded (Φ h)) (a : Fin n → P)
    (ha : GlobalFrames.IsInDomain a) (h : K) : evalQuotient Φ hb a ha h = evalAt a (Φ h) := rfl

lemma evalAt_linear {a : Fin n → P} (ha : GlobalFrames.IsInDomain a) {r : ℕ} (c : Fin r → P)
    (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, IsBounded (f s)) :
    evalAt a (∑ s, c s • f s) = ∑ s, c s * evalAt a (f s) := by
  have key : ∀ s : Finset (Fin r), evalAt a (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s * evalAt a (f s) ∧
      IsBounded (∑ s ∈ s, c s • f s) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [eval_zero, hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : IsBounded (c t • f t) := hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, hasBoundedCoeffs_add hb1 ih.2⟩
      rw [eval_add ha hb1 ih.2, ih.1, smul_eq_C_mul, eval_mul ha (hasBoundedCoeffs_C _) (hf t), eval_C]
  exact (key _).1

lemma evalQuotient_near {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : IsValuationCompatible p η Φ)
    {a : Fin n → P} (ha : GlobalFrames.IsInDomain a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ m, ‖a m‖ ≤ ρ) :
    IsDegreeLe (⇑η) (⇑(evalQuotient Φ (hasBoundedCoeffs_of_center hΦ) a ha)) ρ := by
  intro h
  rw [evalQuotient_apply]
  have hb := hasBoundedCoeffs_of_center hΦ h
  have e : evalAt a (Φ h) - η h = evalAt a (Φ h - C (η h)) := by
    rw [eval_sub ha hb (hasBoundedCoeffs_C _), eval_C]
  rw [e]
  have hfil : filtration ρ ‖η h‖ 1 (Φ h - C (η h)) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, _root_.map_sub, hΦ.const, constantCoeff_C, sub_self,
        norm_zero]
      positivity
    · have h1 : 1 - J.degree = 0 := by
        have := (Finsupp.degree_eq_zero_iff J).not.2 hJ
        omega
      rw [h1, pow_zero, mul_one, _root_.map_sub, coeff_C, if_neg hJ, sub_zero]
      exact hΦ.contr h J
  have hn := norm_evalAt_of_mem_filtration hρ0 hρ1 hρ (_root_.norm_nonneg _) hfil
  rw [pow_one] at hn
  linarith [hn]

theorem point_unique {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : IsValuationCompatible p η Φ) {a a' : Fin n → P} (ha : GlobalFrames.IsInDomain a) (ha' : GlobalFrames.IsInDomain a')
    (h : ∀ g, evalAt a (Φ g) = evalAt a' (Φ g)) : a = a' := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hra, hra'⟩ := exists_radius_of_large ha ha'
  funext m
  by_contra hne
  have hx : 0 < ‖a m - a' m‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖a m - a' m‖ ≤ 2 * ρ ^ p ^ N := by
    intro N
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen N m 2 (by norm_num)
    set W := ∑ s, as s • Φ (hs s) - X m
    have hWb : IsBounded W :=
      hasBoundedCoeffs_sub (hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_center hΦ _)) (hasBoundedCoeffs_X m)
    have hev : ∀ b : Fin n → P, GlobalFrames.IsInDomain b →
        evalAt b W = ∑ s, as s * evalAt b (Φ (hs s)) - b m := fun b hb => by
      rw [eval_sub hb (hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_center hΦ _)) (hasBoundedCoeffs_X m),
        evalAt_linear hb _ _ (fun s => hasBoundedCoeffs_of_center hΦ _), eval_X]
    have hfil : filtration ρ 2 (p ^ N) W := by
      intro J
      by_cases hJ : ∀ i, J i < p ^ N
      · rw [_root_.map_sub, hco J hJ, sub_self, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i, hi⟩ := hJ
        have h0 : p ^ N - J.degree = 0 := by
          have := le_degree (n := n) J i
          omega
        rw [h0, pow_zero, mul_one, _root_.map_sub]
        refine (norm_sub_le _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine sum_le _ _ (by norm_num) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (_root_.norm_nonneg _)).trans (hcost s)
        · rw [coeff_X]
          split_ifs <;> norm_num
    have e : a m - a' m = evalAt a' W - evalAt a W := by
      rw [hev a ha, hev a' ha']
      simp only [h]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (max_le ?_ ?_)
    · exact norm_evalAt_of_mem_filtration hρ0 hρ1.le hra' (by norm_num) hfil
    · exact norm_evalAt_of_mem_filtration hρ0 hρ1.le hra (by norm_num) hfil
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx (by norm_num : (0:ℝ) < 2)) hρ1
  have h1 := hbound N
  have h2 : ρ ^ p ^ N ≤ ρ ^ N :=
    pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at hN
  linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
