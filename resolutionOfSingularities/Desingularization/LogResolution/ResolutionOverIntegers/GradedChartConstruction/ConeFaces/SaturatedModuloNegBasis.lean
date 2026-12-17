import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
universe u

theorem isSaturatedModuloNegBasis : IsSaturatedModuloNegBasis := by
  intro r l M0 U hM y N hN hy
  have key : ∀ q ∈ AddSubmonoid.closure
      {q : (Fin r → ℤ) × (Fin l → ℤ) | ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), 0)},
      ∃ t : Fin r → ℤ, (∀ i, i ∉ U → t i = 0) ∧ (t, (0 : Fin l → ℤ)) ∈ M0 ∧ q = (-t, 0) := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨Pi.single i 1, fun j hj => ?_, hM i, rfl⟩
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      exact Pi.single_eq_of_ne hji _
    | zero => exact ⟨0, fun _ _ => rfl, M0.zero_mem, by rw [neg_zero, Prod.mk_zero_zero]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨t1, h1, m1, rfl⟩ := hx
      obtain ⟨t2, h2, m2, rfl⟩ := hx'
      refine ⟨t1 + t2, fun i hi => by simp [h1 i hi, h2 i hi], ?_, ?_⟩
      · have h := M0.add_mem m1 m2
        rwa [Prod.mk_add_mk, add_zero] at h
      · rw [Prod.mk_add_mk, neg_add, add_zero]
  obtain ⟨m, hm, b, hb, hmb⟩ := AddSubmonoid.mem_sup.mp hy
  obtain ⟨t, ht, htM, rfl⟩ := key b hb
  refine ⟨-t, fun i hi => by simp [ht i hi], N, hN, ?_⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hw : ((-t, (0 : Fin l → ℤ)) : (Fin r → ℤ) × (Fin l → ℤ)) = -(t, 0) := by
    rw [Prod.neg_mk, neg_zero]
  have e : (N' + 1) • (y - (-t, 0)) = m + N' • (t, (0 : Fin l → ℤ)) := by
    rw [hw, sub_neg_eq_add, smul_add, ← hmb, hw, succ_nsmul]
    abel
  rw [e]
  exact M0.add_mem hm (AddSubmonoid.nsmul_mem _ htM _)

theorem valuationNonnegOfIsIntegral (k : Type u) [CommRing k] : ValuationNonnegOfIsIntegral k := by
  intro K' _ _ B ν hB f hf
  by_contra hlt
  rw [not_le] at hlt
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hlt
    exact not_top_lt hlt
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.top_iff ν).not.mpr hf0)
  have ha0 : a < 0 := by
    rw [← ha] at hlt
    exact_mod_cast hlt
  obtain ⟨P, hPm, hP⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_one,
    one_mul] at hP
  have hpow : ν (f ^ P.natDegree) = (((P.natDegree : ℤ) * a : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : (((P.natDegree : ℤ) * a : ℤ) : WithTop ℤ) <
      ν (∑ i ∈ Finset.range P.natDegree, algebraMap B K' (P.coeff i) * f ^ i) := by
    refine Finset.sum_induction _ (fun y => (((P.natDegree : ℤ) * a : ℤ) : WithTop ℤ) < ν y)
      ?_ ?_ ?_
    · intro y z hy hz
      exact lt_of_lt_of_le (lt_min hy hz) (AddValuation.map_add ν y z)
    · rw [AddValuation.map_zero]
      exact WithTop.coe_lt_top _
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [AddValuation.map_mul, AddValuation.map_pow, ← ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
      have h1 : 0 ≤ ν (algebraMap B K' (P.coeff i)) := hB _ (P.coeff i).2
      have h2 : (((P.natDegree : ℤ) * a : ℤ) : WithTop ℤ) < (((i : ℤ) * a : ℤ) : WithTop ℤ) := by
        have hin : (i : ℤ) < P.natDegree := by exact_mod_cast hi'
        have : (P.natDegree : ℤ) * a < (i : ℤ) * a := by nlinarith
        exact_mod_cast this
      exact lt_of_lt_of_le h2 (le_add_of_nonneg_left h1)
  have heq := eq_neg_of_add_eq_zero_right hP
  rw [heq, AddValuation.map_neg] at hpow
  rw [hpow] at hsum
  exact lt_irrefl _ hsum

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
