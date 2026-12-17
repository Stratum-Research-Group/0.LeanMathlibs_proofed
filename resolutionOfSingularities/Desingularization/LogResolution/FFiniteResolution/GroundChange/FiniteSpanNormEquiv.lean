import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
open scoped NNReal Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange

open Desingularization.LogResolution.ThickLocalUniformization

private theorem exists_norm_coeff_le_mul_norm_sum {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {ι : Type} [Fintype ι] (b : ι → V)
    (hb : LinearIndependent 𝕜 b) :
    ∃ C : ℝ≥0, ∀ (a : ι → 𝕜) (i : ι), ‖a i‖₊ ≤ C * ‖∑ j, a j • b j‖₊ := by
  classical
  let B := Module.Basis.span hb
  let f := B.equivFunL.toContinuousLinearMap
  refine ⟨‖f‖₊, fun a i => ?_⟩
  have h1 : f (B.equivFun.symm a) = a := B.equivFun.apply_symm_apply a
  have h2 : ((B.equivFun.symm a : Submodule.span 𝕜 (Set.range b)) : V) = ∑ j, a j • b j := by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Module.Basis.span_apply]
  calc ‖a i‖₊ ≤ ‖a‖₊ := nnnorm_le_pi_nnnorm a i
    _ = ‖f (B.equivFun.symm a)‖₊ := by rw [h1]
    _ ≤ ‖f‖₊ * ‖B.equivFun.symm a‖₊ := f.le_opNNNorm _
    _ = ‖f‖₊ * ‖∑ j, a j • b j‖₊ := by rw [← h2]; rfl

private noncomputable def absoluteValueOfValuation {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (w x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h : w (x + y) ≤ w x + w y := (w.map_add x y).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem finiteSpanNormEquivClosed : FiniteSpanNormEquivClosed.{u} := by
  intro Ω _ w hw E hE hnt ι _ b
  letI : NormedField Ω := (absoluteValueOfValuation w).toNormedField
  have hn : ∀ z : Ω, ‖z‖ = (w z : ℝ) := fun z => rfl
  letI : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne (by
    refine hnt.elim fun x hx => ⟨⟨x, hx.1⟩, ?_, ?_⟩
    · intro h0
      apply hx.2.1
      have : x = 0 := congrArg Subtype.val h0
      rw [this, map_zero]
    · show ‖x‖ ≠ 1
      rw [hn]
      exact_mod_cast hx.2.2)
  letI : NormedSpace E Ω :=
    { norm_smul_le := fun e x => by
        show ‖(e : Ω) * x‖ ≤ ‖(e : Ω)‖ * ‖x‖
        exact (norm_mul _ _).le }
  have hd : ∀ x y : Ω, dist x y = (w (x - y) : ℝ) := fun x y => by rw [dist_eq_norm]; rfl
  haveI : CompleteSpace E := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    rw [Metric.cauchySeq_iff] at hu
    have hc := hw (fun n => (u n : Ω)) (fun ε hε => by
      have h := hu (ε : ℝ) (by exact_mod_cast hε)
      refine h.elim fun N hN => ⟨N, fun m hm n hn' => ?_⟩
      have h' := hN m hm n hn'
      rw [Subtype.dist_eq, hd] at h'
      exact_mod_cast h')
    refine hc.elim fun y hy => ?_
    have hyE : y ∈ E := hE y (fun ε hε => by
      refine (hy ε hε).elim fun N hN => ⟨(u N : Ω), (u N).2, ?_⟩
      rw [Valuation.map_sub_swap]
      exact hN N le_rfl)
    refine ⟨⟨y, hyE⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    refine (hy ε.toNNReal (Real.toNNReal_pos.2 hε)).elim fun N hN => ⟨N, fun n hn' => ?_⟩
    rw [Subtype.dist_eq, hd]
    exact Real.lt_toNNReal_iff_coe_lt.1 (hN n hn')
  refine ⟨fun hb => ?_, fun x hx => ?_⟩
  · have h := exists_norm_coeff_le_mul_norm_sum (𝕜 := E) (V := Ω) b hb
    refine h.elim fun C hC => ⟨(C + 1)⁻¹, by positivity, fun a i => ?_⟩
    have h1 := hC a i
    have h2 : ‖a i‖₊ = w (a i : Ω) := NNReal.eq rfl
    have h3 : ‖∑ j, a j • b j‖₊ = w (∑ j, (a j : Ω) * b j) := NNReal.eq rfl
    rw [h2, h3] at h1
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · haveI : FiniteDimensional E (Submodule.span E (Set.range b)) :=
      FiniteDimensional.span_of_finite E (Set.finite_range b)
    have hcl : IsClosed ((Submodule.span E (Set.range b) : Submodule E Ω) : Set Ω) :=
      Submodule.closed_of_finiteDimensional _
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine (hx ε.toNNReal (Real.toNNReal_pos.2 hε)).elim fun y hy => ⟨y, hy.1, ?_⟩
    rw [hd]
    exact Real.lt_toNNReal_iff_coe_lt.1 hy.2

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange
