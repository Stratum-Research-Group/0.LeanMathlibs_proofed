import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiniteResidueOrbit
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

section
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem generator_mul_mem_span (P L : Subfield K) {x y : K} (hx : x ∈ Submodule.span P (L : Set K))
    (hy : y ∈ Submodule.span P (L : Set K)) : x * y ∈ Submodule.span P (L : Set K) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact L.mul_mem ha hb

theorem generator_closure_le_span (P L : Subfield K) {x : K}
    (hx : x ∈ Subring.closure ((P : Set K) ∪ (L : Set K))) : x ∈ Submodule.span P (L : Set K) := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · have : x = (⟨x, hx⟩ : P) • (1 : K) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span L.one_mem)
    · exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | one => exact Submodule.subset_span L.one_mem
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | neg x _ hx => exact Submodule.neg_mem _ hx
  | mul x y _ _ hx hy => exact generator_mul_mem_span P L hx hy

theorem generator_coeff [CompleteSpace K] (S : IntermediateFieldData K) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r)
    {c : K} (hc : c ∈ S.fixingSubgroup) (hc1 : ‖c‖ ≤ 1) :
    ∃ n d : K, n ∈ Submodule.span S.P (S.L : Set K) ∧ d ∈ Submodule.span S.P (S.L : Set K) ∧
      ‖n‖ ≤ 1 ∧ ‖d‖ = 1 ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction c = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction n / Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction d := by
  have hcl : c ∈ closure (S.fieldEquiv : Set K) := hc
  obtain ⟨f, hfF, hcf⟩ := Metric.mem_closure_iff.1 hcl 1 one_pos
  rw [dist_eq_norm] at hcf
  have hf1 : ‖f‖ ≤ 1 := by
    have : f = c + (f - c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hc1 (by rw [norm_sub_rev]; exact hcf.le))
  have hcf' : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction c = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction f := (residue_eq_residue_iff hc1 hf1).2 hcf
  have hFE : S.fieldEquiv = Subfield.closure ((S.P : Set K) ∪ (S.L : Set K)) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  rw [hFE] at hfF
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hfF
  have hys := generator_closure_le_span S.P S.L hy
  have hzs := generator_closure_le_span S.P S.L hz
  have h1s : (1 : K) ∈ Submodule.span S.P (S.L : Set K) := Submodule.subset_span S.L.one_mem
  by_cases hz0 : z = 0
  · refine ⟨0, 1, Submodule.zero_mem _, h1s, by simp, by simp, ?_⟩
    rw [hcf', ← hyz, hz0, _root_.div_zero, residue_zero, zero_div]
  obtain ⟨t, htP, htn⟩ := honto ‖z‖ (norm_nonneg _)
  have ht0 : t ≠ 0 := by
    intro h; rw [h, norm_zero] at htn; exact hz0 (norm_eq_zero.1 htn.symm)
  have hsm : ∀ w ∈ Submodule.span S.P (S.L : Set K),
      t⁻¹ * w ∈ Submodule.span S.P (S.L : Set K) := by
    intro w hw
    have : t⁻¹ * w = (⟨t⁻¹, S.P.inv_mem htP⟩ : S.P) • w := by rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hw
  have hd1 : ‖t⁻¹ * z‖ = 1 := by
    rw [norm_mul, norm_inv, htn]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)
  have hfe : t⁻¹ * y = f * (t⁻¹ * z) := by
    rw [← hyz]; field_simp
  have hn1 : ‖t⁻¹ * y‖ ≤ 1 := by rw [hfe, norm_mul, hd1, mul_one]; exact hf1
  refine ⟨t⁻¹ * y, t⁻¹ * z, hsm y hys, hsm z hzs, hn1, hd1, ?_⟩
  have hrd : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (t⁻¹ * z) ≠ 0 := (residue_ne_zero_iff hd1.le).2 hd1
  rw [hcf', hfe, residue_mul hf1 hd1.le, mul_div_assoc, div_self hrd, mul_one]

end

theorem exists_generator_repr {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : IntermediateFieldData K)
    (F : ReductionData S) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) (a : Fin F.m) :
    ∃ (D : ℕ) (n d : Fin D → K), (∀ j, n j ∈ Submodule.span S.P (S.L : Set K) ∧
      d j ∈ Submodule.span S.P (S.L : Set K) ∧ ‖n j‖ ≤ 1 ∧ ‖d j‖ = 1) ∧
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a) = ∑ j, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (n j) / Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (d j) * Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ ^ (j : ℕ) := by
  have hs := S.invariantField_spec
  obtain ⟨Fp, hFH, hFd, hFe⟩ :=
    repr_of_root S.fixingSubgroup hs.1 hs.2.2.1 hs.2.2.2.2.1 (F.point a) (F.x_mem a)
  have hd' : Fp.degree < (minpoly (residueSet S.fixingSubgroup) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ)).natDegree := by
    rw [← hs.2.1]; exact hFd
  have hco : ∀ i, ‖Fp.coeff i‖ ≤ 1 := fun i =>
    (isOrthogonal S.fixingSubgroup S.invariantField_unramified.1 S.valuation_generator_le_one rfl hFH hd' i).trans (hFe ▸ F.x_one a)
  have key : ∀ j : Fin S.minpolyGenerator.natDegree, ∃ n d : K, n ∈ Submodule.span S.P (S.L : Set K) ∧
      d ∈ Submodule.span S.P (S.L : Set K) ∧ ‖n‖ ≤ 1 ∧ ‖d‖ = 1 ∧
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (Fp.coeff j) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction n / Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction d := fun j => generator_coeff S honto (hFH j) (hco j)
  choose n d hn using key
  refine ⟨S.minpolyGenerator.natDegree, n, d,
    fun j => ⟨(hn j).1, (hn j).2.1, (hn j).2.2.1, (hn j).2.2.2.1⟩, ?_⟩
  have hθ := S.valuation_generator_le_one
  have hpow : ∀ i : ℕ, ‖S.θ ^ i‖ ≤ 1 := fun i => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hθ
  rw [← hFe, eval_eq_sum_of_degree_lt hFd, residue_sum _ _ fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hco i) (norm_nonneg _) (hpow i)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (Fp.coeff i * S.θ ^ i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_mul (hco j) (hpow j), residue_pow hθ, (hn j).2.2.2.2]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
