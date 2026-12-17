import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ScaleRoots
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem sup_eq_of_mem (Kc : Subfield Kb) {θ θ' : Kb} (h1 : θ' ∈ Kc ⊔ Subfield.closure {θ})
    (h2 : θ ∈ Kc ⊔ Subfield.closure {θ'}) :
    Kc ⊔ Subfield.closure {θ'} = Kc ⊔ Subfield.closure {θ} := by
  apply le_antisymm
  · exact sup_le le_sup_left (Subfield.closure_le.2 (Set.singleton_subset_iff.2 h1))
  · exact sup_le le_sup_left (Subfield.closure_le.2 (Set.singleton_subset_iff.2 h2))

theorem mem_sup_self (Kc : Subfield Kb) (θ : Kb) : θ ∈ Kc ⊔ Subfield.closure {θ} :=
  (le_sup_right : Subfield.closure {θ} ≤ Kc ⊔ Subfield.closure {θ}) (Subfield.subset_closure rfl)

theorem mem_sup_of_mem (Kc : Subfield Kb) (θ : Kb) {x : Kb} (hx : x ∈ Kc) :
    x ∈ Kc ⊔ Subfield.closure {θ} :=
  (le_sup_left : Kc ≤ Kc ⊔ Subfield.closure {θ}) hx

theorem isIntegral_of_mem (Kc : Subfield Kb) {θ : Kb} (hθ : IsIntegral Kc θ) {x : Kb}
    (hx : x ∈ Kc ⊔ Subfield.closure {θ}) : IsIntegral Kc x := by
  rw [sup_closure_eq] at hx
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  have := (Algebra.IsIntegral.isIntegral (R := Kc)
    (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ})).algebraMap (B := Kb)
  simpa using this

theorem sup_smul (Kc : Subfield Kb) {c : Kb} (hc : c ∈ Kc) (hc0 : c ≠ 0) (θ : Kb) :
    Kc ⊔ Subfield.closure {c * θ} = Kc ⊔ Subfield.closure {θ} := by
  apply sup_eq_of_mem
  · exact Subfield.mul_mem _ (mem_sup_of_mem Kc θ hc) (mem_sup_self Kc θ)
  · have e : θ = c⁻¹ * (c * θ) := by field_simp
    have h := Subfield.mul_mem _ (mem_sup_of_mem Kc (c * θ) (Kc.inv_mem hc))
      (mem_sup_self Kc (c * θ))
    rwa [← e] at h

theorem isSeparable_of_simple_root (L : Subfield Kb) (f : Kb[X]) (hf : ∀ i, f.coeff i ∈ L) {x : Kb}
    (h0 : f.eval x = 0) (h1 : f.derivative.eval x ≠ 0) : IsSeparable L x := by
  have hl : f ∈ lifts (algebraMap L Kb) :=
    (lifts_iff_coeff_lifts (f := algebraMap L Kb) f).2 fun n => ⟨⟨_, hf n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts f).1 hl
  have hq0 : aeval x q = 0 := by rw [← eval_map_algebraMap, hq, h0]
  have hf0 : f ≠ 0 := by rintro rfl; simp at h1
  have hqne : q ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hq; exact hf0 hq.symm
  have hint : IsIntegral L x := (show IsAlgebraic L x from ⟨q, hqne, hq0⟩).isIntegral
  obtain ⟨r, hr⟩ := minpoly.dvd L x hq0
  have hm : (minpoly L x).derivative ≠ 0 := by
    intro hd
    have e : f.derivative =
        ((minpoly L x).map (algebraMap L Kb)).derivative * r.map (algebraMap L Kb) +
        (minpoly L x).map (algebraMap L Kb) * (r.map (algebraMap L Kb)).derivative := by
      rw [← hq, hr, Polynomial.map_mul, derivative_mul]
    rw [derivative_map, hd, Polynomial.map_zero, zero_mul, zero_add] at e
    apply h1
    rw [e, eval_mul, eval_map_algebraMap, minpoly.aeval, zero_mul]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hm

theorem exists_approx_polynomial (Kc L : Subfield Kb)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (f : Kb[X])
    (hf : ∀ i, f.coeff i ∈ Kc ∧ ‖f.coeff i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f₁ : Kb[X], (∀ i, f₁.coeff i ∈ L ∧ ‖f₁.coeff i‖ ≤ 1) ∧ ∀ i, ‖(f₁ - f).coeff i‖ ≤ ε := by
  have hb : ∀ i, ∃ y ∈ L, ‖f.coeff i - y‖ < ε := fun i => hdense _ (hf i).1 ε hε
  choose b hbL hbε using hb
  set n := f.natDegree
  refine ⟨∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i, fun i => ?_, fun i => ?_⟩ <;>
    simp only [coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
  · split_ifs with h
    · refine ⟨hbL i, ?_⟩
      have e : b i = f.coeff i + -(f.coeff i - b i) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf i).2 ?_)
      rw [norm_neg]
      exact (hbε i).le.trans hε1
    · simp [L.zero_mem]
  · split_ifs with h
    · rw [← norm_neg, neg_sub]
      exact (hbε i).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
      exact hε.le

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
