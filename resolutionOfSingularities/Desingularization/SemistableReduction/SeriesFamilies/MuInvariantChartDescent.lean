import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.FiniteWeightSpan
import Desingularization.SemistableReduction.SeriesFamilies.NormalizeAdjoinComap
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem muInvariantChartDescends (hb : SubalgebraSpectrumProperties k) : MuInvariantChartDescends k := by
  intro K K' _ _ _ _ i μ E M c ht _ hM hE hinv hu
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hc := LaurentEvaluation.ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨H, hH, hHE⟩ := LaurentEvaluation.exists_homogeneous_generators i μ hμ hinv hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin k (Set.range (fun t : H => (t : K'))) = E := by
    have hr : Set.range (fun t : H => (t : K')) = (H : Set K') := by
      ext x
      simp
    rw [hr, hHE]
  refine ⟨⟨LaurentEvaluation.fg_comap i μ hμ ht hh hE' hM hu, LaurentEvaluation.exists_eq_div_mem_comap i μ ht hE hinv hM hu, fun x hx => ?_⟩,
    fun l => LaurentEvaluation.exists_finite_weight_span_eq hb i μ hμ ht hinv hh hE' hM hu l,
    fun R' hR => LaurentEvaluation.comap_mem_spec_comap hb i μ ht hinv hM hu hR, fun C => LaurentEvaluation.comap_normalize_adjoin_eq i μ hμ ht hM hc C⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap i →ₐ[k] E := (i.comp (E.comap i).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.SemistableReduction.BallFamilies
