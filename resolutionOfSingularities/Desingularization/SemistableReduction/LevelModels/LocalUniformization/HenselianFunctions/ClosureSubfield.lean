import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CongruenceInUnitBall
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def closureSubfield (K : IntermediateField k Ω) : Subfield Ω := K.toSubfield.topologicalClosure

theorem mem_closureSubfield_iff {x : Ω} : x ∈ closureSubfield K ↔ x ∈ closure (K : Set Ω) := Iff.rfl

theorem mem_closureSubfield_of_mem {x : Ω} (hx : x ∈ K) : x ∈ closureSubfield K := Subfield.le_topologicalClosure _ hx

def CoeffsMemClosure (K : IntermediateField k Ω) {e : ℕ} (Φ : MvPolynomial (Fin e) Ω) : Prop := ∀ d, Φ.coeff d ∈ closureSubfield K

theorem CoeffsMemClosure.mul {e : ℕ} {Φ Ψ : MvPolynomial (Fin e) Ω} (h1 : CoeffsMemClosure K Φ) (h2 : CoeffsMemClosure K Ψ) : CoeffsMemClosure K (Φ * Ψ) :=
  fun d => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (h1 _) (h2 _)

theorem CoeffsMemClosure.const {e : ℕ} {c : Ω} (hc : c ∈ closureSubfield K) : CoeffsMemClosure K (MvPolynomial.C c : MvPolynomial (Fin e) Ω) := fun d => by
  rw [coeff_C]; split_ifs; exacts [hc, zero_mem _]

theorem CoeffsMemClosure.one {e : ℕ} : CoeffsMemClosure K (1 : MvPolynomial (Fin e) Ω) := by
  rw [← C_1]; exact CoeffsMemClosure.const (one_mem _)

theorem CoeffsMemClosure.pow {e : ℕ} {Φ : MvPolynomial (Fin e) Ω} (h : CoeffsMemClosure K Φ) (n : ℕ) : CoeffsMemClosure K (Φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact CoeffsMemClosure.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem CoeffsMemClosure.sum {e : ℕ} {ι : Type*} (s : Finset ι) {Φ : ι → MvPolynomial (Fin e) Ω} (h : ∀ i ∈ s, CoeffsMemClosure K (Φ i)) :
    CoeffsMemClosure K (∑ i ∈ s, Φ i) := fun d => by rw [coeff_sum]; exact sum_mem fun i hi => h i hi d

theorem CoeffsMemClosure.monomial {e : ℕ} {c : Ω} (hc : c ∈ closureSubfield K) (d₀ : Fin e →₀ ℕ) : CoeffsMemClosure K (MvPolynomial.monomial d₀ c) := fun d => by
  rw [coeff_monomial]; split_ifs; exacts [hc, zero_mem _]

theorem norm_coeff_le_norm_eval_of_isGaussOver [CompleteSpace Ω] (hG : GaussNormOfRestrictedSeries.{u}) {e : ℕ} {s' : Fin e → Ω}
    (hs' : IsGaussOver (K.toSubfield : Set Ω) s' 1) (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : CoeffsMemClosure K Φ) (d : Fin e →₀ ℕ) : ‖Φ.coeff d‖ ≤ ‖eval s' Φ‖ := by
  have ht : Tendsto (fun d => Φ.coeff d) cofinite (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact (Φ.support.finite_toSet.eventually_cofinite_notMem).mono fun d hd => (notMem_support_iff.1 hd).symm
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield e s' 1 one_pos le_rfl hs' hs1 (fun d => Φ.coeff d) ht hΦ
  have e1 : (∑' d, Φ.coeff d * ∏ i, s' i ^ d i) = eval s' Φ := by
    rw [tsum_eq_sum (s := Φ.support) (fun d hd => by rw [notMem_support_iff.1 hd, zero_mul]), eval_eq']
  rw [e1] at h1
  have := h2 d
  simp only [one_pow, mul_one] at this h1
  rw [h1]; exact this

theorem exists_mem_support_norm_eval_le_norm_coeff {e : ℕ} {s' : Fin e → Ω} (hs1 : ∀ i, ‖s' i‖ ≤ 1) (Φ : MvPolynomial (Fin e) Ω)
    (hΦ : Φ ≠ 0) : ∃ d ∈ Φ.support, ‖eval s' Φ‖ ≤ ‖Φ.coeff d‖ := by
  obtain ⟨d, hd, hmax⟩ := Φ.support.exists_max_image (fun d => ‖Φ.coeff d‖) (support_nonempty.2 hΦ)
  refine ⟨d, hd, ?_⟩
  rw [eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d' hd' => ?_
  rw [norm_mul, norm_prod]
  calc _ ≤ ‖Φ.coeff d'‖ * 1 := mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hmax d' hd'

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
