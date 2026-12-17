import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.Specialization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (x : ι → Ω) (M : ℝ≥0) (hM : 0 < M)
    (h : ∀ i ∈ s, ‖x i‖₊ < M) : ‖∑ i ∈ s, x i‖₊ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans_lt
      (max_lt (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

noncomputable def truncPolynomialMap (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ) :
    MvPolynomial (Fin N) L :=
  ∑ m ∈ p.support, ∑ e ∈ Finset.range E,
    monomial (m + Finsupp.single j e) (PowerSeries.coeff e (A.τ (p.coeff m)) * z' ^ e)

theorem eval₂_truncPolynomialMap (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ)
    (a : Fin N → Ω) :
    eval₂ (L.val : L →+* Ω) a (truncPolynomialMap A z' j p E) =
      ∑ m ∈ p.support, (m.prod fun i k => a i ^ k) *
        ∑ e ∈ Finset.range E, A.coeff e (p.coeff m) * ((z' : Ω) * a j) ^ e := by
  unfold truncPolynomialMap
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval₂_monomial, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  simp only [PowerSeriesFlow.coeff, expansionCoeff, RingHom.coe_coe, map_mul, map_pow]
  simp only [mul_pow]
  show (_ : Ω) * (_ : Ω) ^ e * _ = _
  simp only [IntermediateField.coe_val]
  ring

theorem truncPolynomialMap_coeff (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (p : MvPolynomial (Fin N) L) (E : ℕ)
    (m₀ : Fin N →₀ ℕ) :
    (((truncPolynomialMap A z' j p E).coeff m₀ : L) : Ω) =
      ∑ x ∈ p.support ×ˢ Finset.range E,
        if x.1 + Finsupp.single j x.2 = m₀ then A.coeff x.2 (p.coeff x.1) * (z' : Ω) ^ x.2 else 0 := by
  classical
  unfold truncPolynomialMap
  rw [Finset.sum_product]
  simp only [coeff_sum, coeff_monomial]
  push_cast
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [PowerSeriesFlow.coeff, expansionCoeff]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem eval₂_specializationAlgHom_eq_sum (p : MvPolynomial (Fin N) L) :
    eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p = ∑ m ∈ p.support, (m.prod fun i k => a i ^ k) * specializationAlgHom A hG z' j hz (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂_monomial]; simp only [RingHom.coe_coe]; ring

include hz in
theorem nnnorm_coeff_le_nnnorm_eval₂_specializationAlgHom (p : MvPolynomial (Fin N) L) (hp : ∀ m, ((p.coeff m : L) : Ω) ∈ A.Sg) (d : Fin N →₀ ℕ) :
    ‖((p.coeff d : L) : Ω)‖₊ ≤ ‖eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p‖₊ := by
  classical
  by_cases hne : p.support.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
    simp [hne]
  set c : (Fin N →₀ ℕ) → ℝ≥0 := fun m => ‖((p.coeff m : L) : Ω)‖₊ with hc
  set M := p.support.sup' hne c with hM
  have hMd : ∀ d, c d ≤ M := by
    intro d
    by_cases hd : d ∈ p.support
    · exact Finset.le_sup' c hd
    · rw [MvPolynomial.notMem_support_iff] at hd; simp [hc, hd]
  obtain ⟨m₁, hm₁, hm₁M⟩ := Finset.exists_mem_eq_sup' hne c
  have hMpos : 0 < M := by
    rw [hM, hm₁M]; exact nnnorm_pos.mpr (by simpa using (MvPolynomial.mem_support_iff.mp hm₁))
  have hSne : (p.support.filter fun m => c m = M).Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁, hm₁M.symm⟩⟩
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image _ (fun m : Fin N →₀ ℕ => m j) hSne
  obtain ⟨hm₀s, hm₀M⟩ := Finset.mem_filter.mp hm₀
  have hlt : ∀ m ∈ p.support, m j < m₀ j → c m < M := by
    intro m hm hmj
    refine lt_of_le_of_ne (hMd m) fun heq => ?_
    exact absurd (hmin m (Finset.mem_filter.mpr ⟨hm, heq⟩)) (not_le.mpr hmj)
  have hfixz := isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz
  have hcoef : ∀ E, 1 ≤ E → M ≤ ‖(((truncPolynomialMap A z' j p E).coeff m₀ : L) : Ω)‖₊ := by
    intro E hE
    rw [truncPolynomialMap_coeff]
    have hmem : ((m₀, 0) : (Fin N →₀ ℕ) × ℕ) ∈ p.support ×ˢ Finset.range E :=
      Finset.mem_product.mpr ⟨hm₀s, Finset.mem_range.mpr hE⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finsupp.single_zero, add_zero, if_true, pow_zero, mul_one, coeff_zero_apply]
    set R := ∑ x ∈ (p.support ×ˢ Finset.range E).erase (m₀, 0),
      (if x.1 + Finsupp.single j x.2 = m₀ then A.coeff x.2 (p.coeff x.1) * (z' : Ω) ^ x.2 else 0) with hR
    have hRlt : ‖R‖₊ < M := by
      refine nnnorm_sum_lt_of_forall_lt _ _ M hMpos fun x hx => ?_
      obtain ⟨hx0, hx1⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxs, -⟩ := Finset.mem_product.mp hx1
      split_ifs with hxe
      · have hxj : x.1 j + x.2 = m₀ j := by
          have := congrArg (fun m : Fin N →₀ ℕ => m j) hxe
          simpa using this
        have hx2 : x.2 ≠ 0 := by
          intro h0
          apply hx0
          have : x.1 = m₀ := by simpa [h0] using hxe
          ext1 <;> simp [this, h0]
        have hcm := hlt x.1 hxs (by omega)
        rw [nnnorm_mul, nnnorm_pow]
        exact (hfixz _ _).trans_lt hcm
      · simpa using hMpos
    have h1 : M ≤ max ‖((p.coeff m₀ : L) : Ω) + R‖₊ ‖R‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (((p.coeff m₀ : L) : Ω) + R) (-R)
      rw [add_neg_cancel_right, nnnorm_neg] at this
      rw [← hm₀M]; exact this
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hRlt)
  have hlim : Filter.Tendsto (fun E => eval₂ (L.val : L →+* Ω) a (truncPolynomialMap A z' j p E)) Filter.atTop
      (nhds (eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p)) := by
    simp only [eval₂_truncPolynomialMap, eval₂_specializationAlgHom_eq_sum]
    refine tendsto_finsetSum _ fun m _ => (Filter.Tendsto.const_mul _ ?_)
    rw [specializationAlgHom_of_mem_axisRing A hG z' j hz (hp m)]
    exact (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A (hp m)) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)).tendsto_sum_nat
  have hM2 : M ≤ ‖eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a p‖₊ := by
    refine ge_of_tendsto ((continuous_nnnorm.tendsto _).comp hlim) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with E hE
    have h := hG.2 (truncPolynomialMap A z' j p E) m₀
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
    exact (hcoef E hE).trans h
  exact (hMd d).trans hM2

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem exists_mul_coeff_mem_axisRing (A : PowerSeriesFlow L) {N : ℕ} (p : MvPolynomial (Fin N) L) :
    ∃ h : L, (h : Ω) ∈ A.Sg ∧ (h : Ω) ≠ 0 ∧ ∀ m, ((h * p.coeff m : L) : Ω) ∈ A.Sg := by
  classical
  choose n d hn hd hd0 hnd using fun m => exists_num_den_mem_axisRing A (p.coeff m)
  refine ⟨∏ m ∈ p.support, d m, ?_, ?_, fun m => ?_⟩
  · push_cast; exact prod_mem fun m _ => hd m
  · push_cast; exact Finset.prod_ne_zero_iff.mpr fun m _ => hd0 m
  · by_cases hm : m ∈ p.support
    · rw [← Finset.mul_prod_erase _ _ hm]
      have : (d m * ∏ x ∈ p.support.erase m, d x) * p.coeff m = n m * ∏ x ∈ p.support.erase m, d x := by
        rw [← hnd m]; ring
      rw [this]; push_cast
      exact mul_mem (hn m) (prod_mem fun x _ => hd x)
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]; simp

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem isGaussPoint_specializationAlgHom : IsGaussPoint (normValuation Ω) (specializationAlgHom A hG z' j hz) a 1 := by
  refine ⟨hG.1, fun q d => ?_⟩
  obtain ⟨h, hh, hh0, hhq⟩ := exists_mul_coeff_mem_axisRing A q
  have key := nnnorm_coeff_le_nnnorm_eval₂_specializationAlgHom A hG z' j hz (MvPolynomial.C h * q) (fun m => by rw [MvPolynomial.coeff_C_mul]; exact hhq m) d
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at key
  simp only [RingHom.coe_coe] at key
  push_cast at key
  rw [nnnorm_mul, nnnorm_mul, nnnorm_specializationAlgHom] at key
  have hpos : 0 < ‖(h : Ω)‖₊ := nnnorm_pos.mpr hh0
  have := le_of_mul_le_mul_left key hpos
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  show ‖specializationAlgHom A hG z' j hz (q.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (specializationAlgHom A hG z' j hz : L →+* Ω) a q‖₊
  rw [nnnorm_specializationAlgHom]; exact this

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
