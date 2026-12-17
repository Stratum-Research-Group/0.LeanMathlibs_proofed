import Desingularization.LogResolution.AdditivePolynomials.InverseFrameMatrix
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

def frameAffinoid (U : FramedSeriesSetting k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma norm_frame_le_one (a : Fin U.M) : ‖U.x a‖ ≤ 1 := (U.aff.1 a).2

lemma frameAffinoid_eq_sum_frameMatrix (a : Fin U.M) : frameAffinoid U a = ∑ l, ofSubfield (frameMatrix U a l) * ⟨η (U.h l), U.hL _⟩ :=
  Subtype.ext (by simp [frameAffinoid, ofSubfield, frameMatrix, U.x_eq])

lemma coeff_flow_ofSubfield_mem_coeffField (g : U.K') (n : ℕ) : PowerSeries.coeff n (B.ψ (ofSubfield g)) ∈ U.K' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [B.zero]
    exact g.2
  · exact (B.base (ofSubfield g) g.2 n hn).1

lemma coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero {g : U.K'} (hg : (g : P) = 0) (n : ℕ) : PowerSeries.coeff n (B.ψ (ofSubfield g)) = 0 := by
  have h0 : ofSubfield g = 0 := Subtype.ext hg
  rw [h0, coeff_flow_zero]

noncomputable def derivativeMatrix (n : ℕ) (a m : Fin U.M) : P :=
  ∑ l, PowerSeries.coeff n (B.ψ (ofSubfield (frameMatrix U a l))) * frameMatrixInv U l m

lemma coeff_flow_frameAffinoid (n : ℕ) (a : Fin U.M) : PowerSeries.coeff n (B.ψ (frameAffinoid U a)) = ∑ m, derivativeMatrix B n a m * U.x m := by
  rw [frameAffinoid_eq_sum_frameMatrix, map_sum, map_sum]
  simp_rw [map_mul, B.flow_embedding, PowerSeries.coeff_mul_C, map_generators_eq_sum_frameMatrixInv_mul_frame, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [derivativeMatrix, Finset.sum_mul, mul_assoc]

lemma derivativeMatrix_mem_coeffField (n : ℕ) (a m : Fin U.M) : derivativeMatrix B n a m ∈ U.K' :=
  sum_mem fun l _ => mul_mem (coeff_flow_ofSubfield_mem_coeffField B _ n) (frameMatrixInv_mem_coeffField U l m)

lemma norm_derivativeMatrix_le_one (n : ℕ) (a m : Fin U.M) : ‖derivativeMatrix B n a m‖ ≤ 1 := by
  refine (U.orth (fun m => derivativeMatrix B n a m) (fun m => derivativeMatrix_mem_coeffField B n a m) m).trans ?_
  rw [← coeff_flow_frameAffinoid]
  exact (norm_coeff_flow_le B n _).trans (norm_frame_le_one a)

lemma derivativeMatrix_eq_zero_of_lt (n : ℕ) (a m : Fin U.M) (h : a < m) : derivativeMatrix B n a m = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with hal | hla
  · rw [coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero B (U.tri a l hal), zero_mul]
  · rw [frameMatrixInv_eq_zero_of_lt U l m (lt_of_le_of_lt hla h), mul_zero]

lemma derivativeMatrix_zero (a m : Fin U.M) : derivativeMatrix B 0 a m = if a = m then 1 else 0 := by
  rw [← sum_frameMatrix_mul_frameMatrixInv]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [B.zero]
  rfl

lemma derivativeMatrix_self_eq_zero (n : ℕ) (hn : 0 < n) (a : Fin U.M) : derivativeMatrix B n a a = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_trichotomy a l with hal | rfl | hla
  · rw [coeff_flow_ofSubfield_eq_zero_of_coe_eq_zero B (U.tri a l hal), zero_mul]
  · rw [coeff_flow_eq_zero_of_mem_perfectSubfield B _ (U.diag a).1 n hn, zero_mul]
  · rw [frameMatrixInv_eq_zero_of_lt U l a hla, mul_zero]

noncomputable def derivativeMatrixSubfield (n : ℕ) (a m : Fin U.M) : U.K' := ⟨derivativeMatrix B n a m, derivativeMatrix_mem_coeffField B n a m⟩

lemma hasseDerivative_frameAffinoid (n : ℕ) (a : Fin U.M) : hasseDerivative B n (frameAffinoid U a) = ∑ m, ofSubfield (derivativeMatrixSubfield B n a m) * frameAffinoid U m :=
  Subtype.ext (by rw [coe_hasseDerivative, coeff_flow_frameAffinoid]; simp [ofSubfield, derivativeMatrixSubfield, frameAffinoid])

lemma norm_sum_derivativeMatrix_mul_sub_choose_lt_one (i j' : ℕ) (a r : Fin U.M) :
    ‖∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r - ((i + j').choose i : P) * derivativeMatrix B (i + j') a r‖ < 1 := by
  set Err : P := ∑ m, ∑ t ∈ Finset.range i, PowerSeries.coeff (t + 1) (B.ψ (ofSubfield (derivativeMatrixSubfield B j' a m))) *
    PowerSeries.coeff (i - (t + 1)) (B.ψ (frameAffinoid U m))
  have hErr : ‖Err‖ < 1 := by
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun m _ => norm_sum_lt_of_forall_lt _ _ one_pos fun t _ => ?_
    rw [norm_mul]
    calc _ ≤ ‖PowerSeries.coeff (t + 1) (B.ψ (ofSubfield (derivativeMatrixSubfield B j' a m)))‖ * 1 :=
          mul_le_mul_of_nonneg_left ((norm_coeff_flow_le B _ _).trans (norm_frame_le_one m)) (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact norm_coeff_flow_ofSubfield_lt_one B _ (norm_derivativeMatrix_le_one B j' a m) _ t.succ_pos
  have E1 : PowerSeries.coeff i (B.ψ (hasseDerivative B j' (frameAffinoid U a))) =
      ((i + j').choose i : P) * ∑ r, derivativeMatrix B (i + j') a r * U.x r := by
    rw [coeff_flow_hasseDerivative, coeff_flow_frameAffinoid]
  have E2 : PowerSeries.coeff i (B.ψ (hasseDerivative B j' (frameAffinoid U a))) =
      Err + ∑ r, (∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r) * U.x r := by
    rw [hasseDerivative_frameAffinoid, map_sum, map_sum]
    simp_rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [B.zero, Nat.sub_zero, coeff_flow_frameAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [ofSubfield, derivativeMatrixSubfield]
    ring
  have key : ∑ r, (∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r - ((i + j').choose i : P) * derivativeMatrix B (i + j') a r) *
      U.x r = -Err := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← E1, E2]
    ring
  refine lt_of_le_of_lt (U.orth (fun r => ∑ m, derivativeMatrix B j' a m * derivativeMatrix B i m r -
    ((i + j').choose i : P) * derivativeMatrix B (i + j') a r) (fun r => ?_) r) ?_
  · exact sub_mem (sum_mem fun m _ => mul_mem (derivativeMatrix_mem_coeffField B _ _ _) (derivativeMatrix_mem_coeffField B _ _ _))
      (mul_mem (natCast_mem _ _) (derivativeMatrix_mem_coeffField B _ _ _))
  · rw [key, norm_neg]
    exact hErr

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
