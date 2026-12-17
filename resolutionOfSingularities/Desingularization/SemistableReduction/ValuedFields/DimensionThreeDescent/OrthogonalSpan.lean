import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.RootLift
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem reduction_lifts (H : Subfield K) {F : K[X]} (hF : MemInverseSet H F) (h1 : finiteSum F 1) :
    polynomialReduction F ∈ lifts (residueSet H).subtype :=
  (lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.coeff n), residue_mem_subring (hF n) (h1 n)⟩, (coeff_reduction F n).symm⟩

theorem isOrthogonal (H : Subfield K) {x : residue K} (hx : IsIntegral (residueSet H) x) {θ : K} (h1 : ‖θ‖ ≤ 1)
    (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ = x) {F : K[X]} (hF : MemInverseSet H F) (hd : F.degree < (minpoly (residueSet H) x).natDegree) :
    ∀ i, ‖F.coeff i‖ ≤ ‖F.eval θ‖ := by
  classical
  by_cases hF0 : F = 0
  · intro i
    simp [hF0]
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun i => ‖F.coeff i‖) ⟨F.natDegree, Finset.mem_range.2 (Nat.lt_succ_self _)⟩
  have hall : ∀ i, ‖F.coeff i‖ ≤ ‖F.coeff i₀‖ := fun i => by
    by_cases hi : i ≤ F.natDegree
    · exact hmax i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact norm_nonneg _
  set t := F.coeff i₀
  have ht0 : t ≠ 0 := by
    intro h
    apply hF0
    ext i
    have := hall i
    rw [h, norm_zero] at this
    rw [coeff_zero]
    exact norm_le_zero_iff.1 this
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set F' := C t⁻¹ * F
  have hF'1 : finiteSum F' 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ htn).2 (hall i)
  have hF'H : MemInverseSet H F' := fun i => by
    rw [coeff_C_mul]
    exact H.mul_mem (H.inv_mem (hF i₀)) (hF i)
  obtain ⟨P, hP⟩ := reduction_lifts H hF'H hF'1
  rw [coe_mapRingHom] at hP
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (fun Q => Q.coeff i₀) hP
    simp only [h, Polynomial.map_zero, coeff_zero, coeff_reduction, F', coeff_C_mul] at this
    have h2 : t⁻¹ * F.coeff i₀ = 1 := inv_mul_cancel₀ ht0
    rw [h2, residue_one] at this
    exact one_ne_zero this.symm
  have hPd : P.degree < (minpoly (residueSet H) x).degree := by
    rw [degree_eq_natDegree (minpoly.ne_zero hx)]
    have : P.degree = (P.map (residueSet H).subtype).degree := (degree_map _ _).symm
    rw [this, hP]
    refine lt_of_le_of_lt ?_ hd
    rw [degree_le_iff_coeff_zero]
    intro m hm
    rw [coeff_reduction, coeff_C_mul, coeff_eq_zero_of_degree_lt hm, mul_zero, residue_zero]
  have hne : Polynomial.aeval x P ≠ 0 := by
    intro h
    exact absurd (minpoly.degree_le_of_ne_zero (residueSet H) x hP0 h) (not_le.2 hPd)
  have hres' : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F'.eval θ) ≠ 0 := by
    rw [residue_eval hF'1 h1, ← hP, hres, eval_map]
    exact hne
  have hn1 : ‖F'.eval θ‖ = 1 := (residue_ne_zero_iff (norm_eval_le hF'1 h1)).1 hres'
  have hnorm : ‖F.eval θ‖ = ‖t‖ := by
    have e : F.eval θ = t * F'.eval θ := by
      simp only [F', eval_mul, eval_C]
      rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    rw [e, norm_mul, hn1, mul_one]
  intro i
  rw [hnorm]
  exact hall i

theorem eval_eq_sum_of_degree_lt {F : K[X]} {d : ℕ} (hd : F.degree < d) (θ : K) :
    F.eval θ = ∑ i ∈ Finset.range d, F.coeff i * θ ^ i := by
  by_cases h0 : F = 0
  · simp [h0]
  · exact eval_eq_sum_range' (by
      rw [degree_eq_natDegree h0] at hd
      exact_mod_cast hd) θ

theorem repr_of_root (H : Subfield K) {μ : K[X]} (hm : μ.Monic) (hμH : MemInverseSet H μ) {θ : K}
    (h0 : μ.eval θ = 0) :
    ∀ z ∈ H ⊔ Subfield.closure {θ}, ∃ F : K[X], MemInverseSet H F ∧ F.degree < μ.natDegree ∧ F.eval θ = z := by
  intro z hz
  obtain ⟨μH, hμH', -, hmH⟩ := lifts_and_degree_eq_and_monic (mem_of_lifts hμH) hm
  have hint : IsIntegral H θ := ⟨μH, hmH, by
    rw [← eval_map]
    exact (show Polynomial.map (algebraMap H K) μH = μ from hμH') ▸ h0⟩
  set A := IntermediateField.adjoin H ({θ} : Set K)
  have hle : H ⊔ Subfield.closure {θ} ≤ A.toSubfield := by
    refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 ?_)
    · exact A.algebraMap_mem ⟨x, hx⟩
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact IntermediateField.mem_adjoin_simple_self H θ
  have hzA : z ∈ A.toSubalgebra := hle hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hzA
  obtain ⟨P, rfl⟩ := hzA
  set F₀ := P.map H.subtype
  have hF₀ : MemInverseSet H F₀ := map_mem H P
  refine ⟨F₀ %ₘ μ, modByMonic_mem hF₀ hμH hm, ?_, ?_⟩
  · rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm
  · have e := modByMonic_add_div F₀ μ
    have hev : F₀.eval θ = (Polynomial.aeval θ) P := by
      simp only [F₀, eval_map, aeval_def]
      rfl
    show eval θ (F₀ %ₘ μ) = Polynomial.aeval θ P
    rw [← hev]
    conv_rhs => rw [← e]
    rw [eval_add, eval_mul, h0, zero_mul, add_zero]

theorem isClosed_span [CompleteSpace K] (H : Subfield K) (hH : IsClosed (H : Set K)) (θ : K) (d : ℕ)
    (hort : ∀ F : K[X], MemInverseSet H F → F.degree < d → ∀ i, ‖F.coeff i‖ ≤ ‖F.eval θ‖) :
    IsClosed {z | ∃ F : K[X], MemInverseSet H F ∧ F.degree < d ∧ F.eval θ = z} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  choose F hFH hFd hFe using hx
  have hcau : ∀ i, CauchySeq fun n => (F n).coeff i := by
    intro i
    have hc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have key := hort (F m - F n) (sub_mem (hFH m) (hFH n))
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hFd m) (hFd n))) i
    rw [coeff_sub, eval_sub, hFe, hFe] at key
    rw [dist_eq_norm]
    exact lt_of_le_of_lt key (by rw [← dist_eq_norm]; exact hN m hm n hn)
  choose c hc using fun i => cauchySeq_tendsto_of_complete (hcau i)
  have hcH : ∀ i, c i ∈ H := fun i =>
    hH.mem_of_tendsto (hc i) (Eventually.of_forall fun n => hFH n i)
  refine ⟨residueLift c d, fun i => ?_, degree_lift_lt _ _, ?_⟩
  · rw [coeff_lift]
    split_ifs
    exacts [hcH i, H.zero_mem]
  · have h1 : Tendsto x atTop (𝓝 (∑ i ∈ Finset.range d, c i * θ ^ i)) := by
      have hx' : x = fun n => ∑ i ∈ Finset.range d, (F n).coeff i * θ ^ i := by
        funext n
        rw [← hFe n, eval_eq_sum_of_degree_lt (hFd n)]
      rw [hx']
      exact tendsto_finsetSum _ fun i _ => (hc i).mul_const _
    rw [eval_eq_sum_of_degree_lt (degree_lift_lt c d), tendsto_nhds_unique hlim h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_lift, if_pos (Finset.mem_range.1 hi)]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
