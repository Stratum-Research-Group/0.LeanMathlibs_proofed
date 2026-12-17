import Foliation.Curves.Local.Derivations.DecompositionGroup
import Foliation.Curves.Local.Derivations.AlgebraicIndependenceOfFrame
import Foliation.Curves.Local.Derivations.FrameTowerBasics

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem addValReal_mem_divisibleValueGroup_of_mem {a : Ω} (ha : a ∈ K) (ha0 : a ≠ 0) : addValReal a ∈ divisibleValueGroup K :=
  Submodule.subset_span ⟨a, ⟨ha, ha0⟩, rfl⟩

section
variable [IsUltrametricDist Ω]

theorem addValReal_mem_divisibleValueGroup_of_Ka {a : Ω} (ha : a ∈ algClosureInCompletion K) (ha0 : a ≠ 0) : addValReal a ∈ divisibleValueGroup K := by
  classical
  have hint : IsIntegral K a := (mem_relAlgClosure_iff _ _).mp ha
  set p := minpoly K a with hpdef
  let f : ℕ → Ω := fun i => algebraMap K Ω (p.coeff i) * a ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), f i = 0 := by
    have := minpoly.aeval K a
    rw [aeval_def, eval₂_eq_sum_range] at this
    exact this
  have hfn : f p.natDegree ≠ 0 := by
    simp only [f, hpdef, (minpoly.monic hint).coeff_natDegree, _root_.map_one, one_mul]
    exact pow_ne_zero _ ha0
  obtain ⟨i, -, j, -, hij, hfi, heq, -⟩ := exists_ne_norm_eq_max_of_sum_eq_zero _ f hsum
    ⟨_, Finset.self_mem_range_succ _, hfn⟩
  have hfj : f j ≠ 0 := by
    intro h0; rw [h0, norm_zero] at heq; exact hfi (norm_eq_zero.mp heq)
  have hci : ((p.coeff i : K) : Ω) ≠ 0 := fun h0 => hfi (by simp [f, h0])
  have hcj : ((p.coeff j : K) : Ω) ≠ 0 := fun h0 => hfj (by simp [f, h0])
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  simp only [f, norm_mul, norm_pow, IntermediateField.algebraMap_apply] at heq
  have hl := congrArg Real.log heq
  rw [Real.log_mul (norm_ne_zero_iff.mpr hci) (pow_ne_zero _ hpos.ne'),
    Real.log_mul (norm_ne_zero_iff.mpr hcj) (pow_ne_zero _ hpos.ne'), Real.log_pow,
    Real.log_pow] at hl
  have hij' : ((i : ℝ) - j) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
  have hlin : ((i : ℝ) - j) * addValReal a = addValReal ((p.coeff j : K) : Ω) - addValReal ((p.coeff i : K) : Ω) := by
    unfold addValReal
    linear_combination (-1 : ℝ) * hl
  have key : addValReal a = ((i : ℝ) - j)⁻¹ * (addValReal ((p.coeff j : K) : Ω) - addValReal ((p.coeff i : K) : Ω)) := by
    rw [← hlin, ← mul_assoc, inv_mul_cancel₀ hij', one_mul]
  have hq : ((i : ℝ) - j)⁻¹ = ((((i : ℚ) - j)⁻¹ : ℚ) : ℝ) := by push_cast; ring
  rw [key, hq, ← Rat.smul_def]
  exact Submodule.smul_mem _ _ (sub_mem (addValReal_mem_divisibleValueGroup_of_mem (p.coeff j).2 hcj)
    (addValReal_mem_divisibleValueGroup_of_mem (p.coeff i).2 hci))

theorem addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup (hS : IsCompletedAlgClosureSetup K) {h : Ω} (h0 : h ≠ 0) : addValReal h ∈ divisibleValueGroup K := by
  obtain ⟨b, hb, hhb⟩ := hS.dense_relAlgClosure.exists_dist_lt h (norm_pos_iff.mpr h0)
  rw [dist_eq_norm] at hhb
  have hnorm : ‖b‖ = ‖h‖ := by
    have e : b = h + (b - h) := by ring
    have hlt : ‖b - h‖ < ‖h‖ := by rw [norm_sub_rev]; exact hhb
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hb0 : b ≠ 0 := by
    intro hb0; rw [hb0, norm_zero] at hnorm; exact h0 (norm_eq_zero.mp hnorm.symm)
  rw [← addValReal_eq_of_norm_eq hnorm]
  exact addValReal_mem_divisibleValueGroup_of_Ka hb hb0

theorem one_le_r (hS : IsCompletedAlgClosureSetup K) {F : MonomialFrame K} (hF : F.IsMonomialFrame) : 1 ≤ F.valueRank := by
  by_contra hr
  have hr0 : F.valueRank = 0 := by omega
  obtain ⟨a, haK, ha0, ha1⟩ := hS.exists_norm_ne_one
  have hmem := hF.valueCoord_span _ (addValReal_mem_divisibleValueGroup_of_mem haK ha0)
  have : IsEmpty (Fin F.valueRank) := by rw [hr0]; infer_instance
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
  unfold addValReal at hmem
  have hlog : Real.log ‖a‖ = 0 := by linarith
  exact ha1 (Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr ha0) hlog)

end

theorem valueGroupAndRankBounds (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : ValueGroupAndRankBounds K F := by
  haveI := h.1.2.1
  have hS : IsCompletedAlgClosureSetup K := h.1.2.2
  have hF : F.IsMonomialFrame := h.2
  refine ⟨fun x hx => addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS hx, fun γ hγ => ⟨F.valuePow γ, frameFieldAlgClosure_le_Ka hF (xpow_mem_frameFieldAlgClosure hF hγ),
    hF.valuePow_ne_zero γ hγ, hF.addValReal_valuePow γ hγ⟩, one_le_r hS hF, r_add_d_le_trdeg hF⟩

end Foliation.Curves.Local.Derivations
