import Foliation.Curves.Local.Derivations.MonomialValuation
import Foliation.Curves.Local.Derivations.OrbitAveraging

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem nu_lt_of_norm_lt {x y : Ω} (h : ‖y‖ < ‖x‖) : addVal x < addVal y := by
  have hx : x ≠ 0 := by intro hx; rw [hx, norm_zero] at h; exact (not_lt.mpr (norm_nonneg y)) h
  by_cases hy : y = 0
  · rw [hy, nu_zero', nu_of_ne hx]; exact EReal.coe_lt_top _
  rw [nu_of_ne hx, nu_of_ne hy, EReal.coe_lt_coe_iff]
  unfold addValReal
  have := Real.log_lt_log (norm_pos_iff.mpr hy) h
  linarith

section
variable [IsUltrametricDist Ω]

theorem nu_lt_br (hS : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} (hL : frameFieldAlgClosure F ≤ L)
    {h : Ω} (hh : h ∉ L) {a : Ω} (ha : a ∈ L) : addVal (h - a) < breadth L h := by
  have h0 : h - a ≠ 0 := fun h0 => hh (by rw [sub_eq_zero.mp h0]; exact ha)
  obtain ⟨⟨c, e⟩, ⟨hc, hc0, he, hdec⟩, -⟩ := existsUnique_unit_xpow_decomp hS hF h0
  simp only at hc hc0 he hdec
  have hγ := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h0
  set x := F.valuePow (addValReal (h - a)) with hx
  have hcx : c * x ∈ L := mul_mem (hL (residueCoordAlgClosure_le_frameFieldAlgClosure hc)) (hL (xpow_mem_frameFieldAlgClosure hF hγ))
  have ha' : a + c * x ∈ L := add_mem ha hcx
  have hdiff : h - (a + c * x) = c * x * e := by
    rw [show h - (a + c * x) = (h - a) - c * x by ring, hdec]; ring
  have hc1 : ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hF c hc hc0
  have he1 : ‖e‖ < 1 := norm_lt_one_of_pos_nu he
  have h1e : ‖1 + e‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact he1.ne'),
      norm_one, max_eq_left he1.le]
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hF.valuePow_ne_zero _ hγ)
  have hlt : ‖h - (a + c * x)‖ < ‖h - a‖ := by
    rw [hdiff, hdec]
    simp only [norm_mul, hc1, h1e, one_mul, mul_one]
    exact mul_lt_of_lt_one_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)) he1
  exact lt_of_lt_of_le (nu_lt_of_norm_lt hlt)
    (le_iSup (fun b : L => addVal (h - (b : Ω))) ⟨a + c * x, ha'⟩)

end

theorem breadthNotAttainedAndApproximation (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : BreadthNotAttainedAndApproximation K F := by
  haveI := h.1.2.1
  refine ⟨fun L hL x hx a ha => nu_lt_br h.1.2.2 h.2 hL.2.1 hx ha, ?_⟩
  intro L L' _ hL' hL x hx a ha
  exact exists_mem_Kh_approx K h.1 L L' hL' hL x hx a ha

end Foliation.Curves.Local.Derivations
