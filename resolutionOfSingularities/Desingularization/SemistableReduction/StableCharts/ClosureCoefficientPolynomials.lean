import Desingularization.SemistableReduction.StableCharts.AevalNormEstimates
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def topologicalClosure (K : IntermediateField k Ω) : Subfield Ω := K.toSubfield.topologicalClosure

theorem mem_topologicalClosure_iff {x : Ω} : x ∈ topologicalClosure K ↔ x ∈ closure (K : Set Ω) := Iff.rfl

theorem mem_topologicalClosure_of_mem {x : Ω} (hx : x ∈ K) : x ∈ topologicalClosure K := Subfield.le_topologicalClosure _ hx

def CoeffsInClosure (K : IntermediateField k Ω) {e : ℕ} (Φ : MvPolynomial (Fin e) Ω) : Prop := ∀ d, Φ.coeff d ∈ topologicalClosure K

theorem CoeffsInClosure.mul {e : ℕ} {Φ Ψ : MvPolynomial (Fin e) Ω} (h1 : CoeffsInClosure K Φ) (h2 : CoeffsInClosure K Ψ) : CoeffsInClosure K (Φ * Ψ) := by
  intro d
  rw [coeff_mul]
  exact sum_mem fun x _ => mul_mem (h1 _) (h2 _)

theorem CoeffsInClosure.constant {e : ℕ} {c : Ω} (hc : c ∈ topologicalClosure K) : CoeffsInClosure K (MvPolynomial.C c : MvPolynomial (Fin e) Ω) := by
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem CoeffsInClosure.one {e : ℕ} : CoeffsInClosure K (1 : MvPolynomial (Fin e) Ω) := by
  rw [← C_1]
  exact CoeffsInClosure.constant (one_mem _)

theorem CoeffsInClosure.pow {e : ℕ} {Φ : MvPolynomial (Fin e) Ω} (h : CoeffsInClosure K Φ) (n : ℕ) : CoeffsInClosure K (Φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact CoeffsInClosure.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem CoeffsInClosure.sum {e : ℕ} {ι : Type*} (s : Finset ι) {Φ : ι → MvPolynomial (Fin e) Ω} (h : ∀ i ∈ s, CoeffsInClosure K (Φ i)) :
    CoeffsInClosure K (∑ i ∈ s, Φ i) := by
  intro d
  rw [coeff_sum]
  exact sum_mem fun i hi => h i hi d

theorem CoeffsInClosure.monomial {e : ℕ} {c : Ω} (hc : c ∈ topologicalClosure K) (d₀ : Fin e →₀ ℕ) : CoeffsInClosure K (MvPolynomial.monomial d₀ c) := by
  intro d
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem norm_coeff_le_norm_eval [CompleteSpace Ω] (hG : RestrictedPowerSeriesGaussNorm.{u}) {e : ℕ} {s' : Fin e → Ω}
    (hs' : IsGaussTupleOver (K.toSubfield : Set Ω) s' 1) (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : CoeffsInClosure K Φ) (d : Fin e →₀ ℕ) : ‖Φ.coeff d‖ ≤ ‖eval s' Φ‖ := by
  have ht : Tendsto (fun d => Φ.coeff d) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact (Φ.support.finite_toSet.eventually_cofinite_notMem).mono fun d hd => (notMem_support_iff.1 hd).symm
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield e s' 1 one_pos le_rfl hs' hs1 (fun d => Φ.coeff d) ht hΦ
  have e1 : (∑' d, Φ.coeff d * ∏ i, s' i ^ d i) = eval s' Φ := by
    rw [tsum_eq_sum (s := Φ.support) (fun d hd => by rw [notMem_support_iff.1 hd, zero_mul]), eval_eq']
  rw [e1] at h1
  have := h2 d
  simp only [one_pow, mul_one] at this h1
  rw [h1]
  exact this

theorem exists_norm_eval_le_norm_coeff {e : ℕ} {s' : Fin e → Ω} (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : Φ ≠ 0) : ∃ d ∈ Φ.support, ‖eval s' Φ‖ ≤ ‖Φ.coeff d‖ := by
  obtain ⟨d, hd, hmax⟩ := Φ.support.exists_max_image (fun d => ‖Φ.coeff d‖) (support_nonempty.2 hΦ)
  refine ⟨d, hd, ?_⟩
  rw [eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d' hd' => ?_
  rw [norm_mul, norm_prod]
  have hp : ∏ i, ‖s' i ^ d' i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc _ ≤ ‖Φ.coeff d'‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hmax d' hd'

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
