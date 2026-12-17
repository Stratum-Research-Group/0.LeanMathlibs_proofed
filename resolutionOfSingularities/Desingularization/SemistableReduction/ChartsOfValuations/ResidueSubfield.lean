import Desingularization.SemistableReduction.ChartsOfValuations.ResidueFieldAlgebraicity
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1} {κ : Type u} [Field κ] [Algebra k κ]
  (ρ : valuationSubalgebra hw →ₐ[k] κ) (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1)

include hρ in
theorem residue_mem_subfield (T : Subfield κ) {R R' : Subalgebra k Ω} {ι : Type} [Fintype ι] {u : ι → Ω} {z : Ω}
    {s : Set Ω} (hR' : R' = localizationAtCenterSubalgebra w (R ⊔ Algebra.adjoin k (insert z s)))
    (hB1 : ∀ f ∈ R ⊔ Algebra.adjoin k (insert z s), w f ≤ 1)
    (hu : ∀ i, u i ∈ R' ∧ w (u i) < 1) (hs : ∀ a ∈ s, MemIdealSpan R' u a)
    (hRv : R ≤ valuationSubalgebra hw) (hT : ∀ f (hf : f ∈ R), ρ ⟨f, hRv hf⟩ ∈ T) (hz : w z ≤ 1)
    (hzT : ρ ⟨z, hz⟩ ∈ T) (hR'v : R' ≤ valuationSubalgebra hw) {f : Ω} (hf : f ∈ R') : ρ ⟨f, hR'v hf⟩ ∈ T := by
  have hRR : R ≤ R' := hR' ▸ (le_sup_left.trans (le_localizationAtCenterSubalgebra _))
  have hzR : z ∈ R' := hR' ▸ le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k (insert z s) ≤ _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hle : ∀ f ∈ R', w f ≤ 1 := hR' ▸ valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1
  have key : ∀ g (hg : g ∈ R ⊔ Algebra.adjoin k (insert z s)), ρ ⟨g, hB1 g hg⟩ ∈ T := by
    intro g hg
    obtain ⟨H, hH, hi⟩ := exists_sub_eval_memIdealSpan_of_mem_sup_adjoin hRR hzR (fun i => (hu i).1) hs hg
    obtain ⟨Q, hQc, -, hv, hQe⟩ := exists_reduction_eval_residue ρ (fun i => hRv (hH i)) hz
    have hwi : w (g - H.eval z) < 1 := hi.valuation_lt_one hle (fun i => (hu i).2)
    have e : (⟨g, hB1 g hg⟩ : valuationSubalgebra hw) = ⟨H.eval z, hv⟩ + ⟨g - H.eval z, hwi.le⟩ :=
      Subtype.ext (by simp)
    rw [e, map_add, (hρ ⟨g - H.eval z, hwi.le⟩).2 hwi, add_zero, hQe, eval_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (by rw [hQc]; exact hT _ (hH n)) (pow_mem hzT _)
  have hf' := hf
  rw [hR'] at hf'
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf'
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have hρh : ρ ⟨h, hB1 h hh⟩ ≠ 0 := fun h' => by
    have := (hρ _).1 h'
    simp [h1] at this
  have e : ρ ⟨f, hR'v hf⟩ = ρ ⟨g, hB1 g hg⟩ / ρ ⟨h, hB1 h hh⟩ := by
    rw [eq_div_iff hρh, ← map_mul]
    congr 1
    exact Subtype.ext (by simp [hfe, div_mul_cancel₀ _ h0])
  rw [e]; exact div_mem (key g hg) (key h hh)

end Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension
