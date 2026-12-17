import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueOrbitFiniteness
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

section
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem mul_mem_span_subfield (P L : Subfield K) {x y : K} (hx : x ∈ Submodule.span P (L : Set K))
    (hy : y ∈ Submodule.span P (L : Set K)) : x * y ∈ Submodule.span P (L : Set K) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact L.mul_mem ha hb

theorem mem_span_of_mem_closure_union (P L : Subfield K) {x : K}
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
  | mul x y _ _ hx hy => exact mul_mem_span_subfield P L hx hy

theorem residue_eq_div_residue_of_mem_span [CompleteSpace K] (S : SimpleRootSetup K) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r)
    {c : K} (hc : c ∈ S.compositumClosure) (hc1 : ‖c‖ ≤ 1) :
    ∃ n d : K, n ∈ Submodule.span S.P (S.L : Set K) ∧ d ∈ Submodule.span S.P (S.L : Set K) ∧
      ‖n‖ ≤ 1 ∧ ‖d‖ = 1 ∧ residue c = residue n / residue d := by
  have hcl : c ∈ closure (S.compositum : Set K) := hc
  obtain ⟨f, hfF, hcf⟩ := Metric.mem_closure_iff.1 hcl 1 one_pos
  rw [dist_eq_norm] at hcf
  have hf1 : ‖f‖ ≤ 1 := by
    have : f = c + (f - c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc1 (by rw [norm_sub_rev]; exact hcf.le))
  have hcf' : residue c = residue f := (residue_eq_residue_iff hc1 hf1).2 hcf
  have hFE : S.compositum = Subfield.closure ((S.P : Set K) ∪ (S.L : Set K)) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  rw [hFE] at hfF
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hfF
  have hys := mem_span_of_mem_closure_union S.P S.L hy
  have hzs := mem_span_of_mem_closure_union S.P S.L hz
  have h1s : (1 : K) ∈ Submodule.span S.P (S.L : Set K) := Submodule.subset_span S.L.one_mem
  by_cases hz0 : z = 0
  · refine ⟨0, 1, Submodule.zero_mem _, h1s, by simp, by simp, ?_⟩
    rw [hcf', ← hyz, hz0, div_zero, residue_zero, zero_div]
  obtain ⟨t, htP, htn⟩ := honto ‖z‖ (norm_nonneg _)
  have ht0 : t ≠ 0 := by
    intro h; rw [h, norm_zero] at htn; exact hz0 (norm_eq_zero.1 htn.symm)
  have hsm : ∀ w ∈ Submodule.span S.P (S.L : Set K), t⁻¹ * w ∈ Submodule.span S.P (S.L : Set K) := by
    intro w hw
    have : t⁻¹ * w = (⟨t⁻¹, S.P.inv_mem htP⟩ : S.P) • w := by rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hw
  have hd1 : ‖t⁻¹ * z‖ = 1 := by
    rw [norm_mul, norm_inv, htn]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)
  have hfe : t⁻¹ * y = f * (t⁻¹ * z) := by
    rw [← hyz]; field_simp
  have hn1 : ‖t⁻¹ * y‖ ≤ 1 := by rw [hfe, norm_mul, hd1, mul_one]; exact hf1
  refine ⟨t⁻¹ * y, t⁻¹ * z, hsm y hys, hsm z hzs, hn1, hd1, ?_⟩
  have hrd : residue (t⁻¹ * z) ≠ 0 := (residue_ne_zero_iff_norm_eq_one hd1.le).2 hd1
  rw [hcf', hfe, residue_mul hf1 hd1.le, mul_div_assoc, div_self hrd, mul_one]

end

theorem residue_frameVector_eq_sum {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : SimpleRootSetup K)
    (F : OrthogonalFrame S) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) (a : Fin F.m) :
    ∃ (D : ℕ) (n d : Fin D → K), (∀ j, n j ∈ Submodule.span S.P (S.L : Set K) ∧
      d j ∈ Submodule.span S.P (S.L : Set K) ∧ ‖n j‖ ≤ 1 ∧ ‖d j‖ = 1) ∧
      residue (F.frameVector a) = ∑ j, residue (n j) / residue (d j) * residue S.θ ^ (j : ℕ) := by
  have hs := S.isUnramifiedFactorization_compositumClosure
  obtain ⟨Fp, hFH, hFd, hFe⟩ :=
    exists_eval_eq_of_mem_adjoin_root S.compositumClosure hs.1 hs.2.2.1 hs.2.2.2.2.1 (F.frameVector a) (F.frameVector_mem a)
  have hd' : Fp.degree < (minpoly (residueSubfield S.compositumClosure) (residue S.θ)).natDegree := by rw [← hs.2.1]; exact hFd
  have hco : ∀ i, ‖Fp.coeff i‖ ≤ 1 := fun i =>
    (norm_coeff_le_norm_eval S.compositumClosure S.isIntegral_residue_root_compositumClosure.1 S.norm_root_le_one rfl hFH hd' i).trans (hFe ▸ F.norm_frameVector_le_one a)
  have key : ∀ j : Fin S.rootFactor.natDegree, ∃ n d : K, n ∈ Submodule.span S.P (S.L : Set K) ∧
      d ∈ Submodule.span S.P (S.L : Set K) ∧ ‖n‖ ≤ 1 ∧ ‖d‖ = 1 ∧
      residue (Fp.coeff j) = residue n / residue d := fun j => residue_eq_div_residue_of_mem_span S honto (hFH j) (hco j)
  choose n d hn using key
  refine ⟨S.rootFactor.natDegree, n, d, fun j => ⟨(hn j).1, (hn j).2.1, (hn j).2.2.1, (hn j).2.2.2.1⟩, ?_⟩
  have hθ := S.norm_root_le_one
  have hpow : ∀ i : ℕ, ‖S.θ ^ i‖ ≤ 1 := fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hθ
  rw [← hFe, eval_eq_sum_range_of_degree_lt hFd, residue_sum _ _ fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hco i) (norm_nonneg _) (hpow i)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => residue (Fp.coeff i * S.θ ^ i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_mul (hco j) (hpow j), residue_pow hθ, (hn j).2.2.2.2]

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
