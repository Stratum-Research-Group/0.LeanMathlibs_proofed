import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRingAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_eq_evalAt_div_evalAt_of_mem_supAdjoinRange {ψ : Ω} (hψ : ψ ∈ supAdjoinRange K a) : ∃ P Q : MvPolynomial (Fin N) K, ψ = evalAt K a P / evalAt K a Q := by
  let T : Subalgebra k Ω := ((MvPolynomial.aeval a : MvPolynomial (Fin N) K →ₐ[K] Ω).range).restrictScalars k
  have hT : ∀ x ∈ T, ∃ P : MvPolynomial (Fin N) K, x = evalAt K a P := by
    rintro x ⟨P, rfl⟩
    exact ⟨P, by show MvPolynomial.aeval a P = _; rw [MvPolynomial.aeval_def]; rfl⟩
  have hle : supAdjoinRange K a ≤ IntermediateField.adjoin k (T : Set Ω) := by
    refine sup_le (fun x hx => subset_adjoin k _ ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp⟩
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hle hψ)
  rw [Algebra.adjoin_eq] at hg hh
  obtain ⟨P, rfl⟩ := hT g hg
  obtain ⟨Q, rfl⟩ := hT h hh
  exact ⟨P, Q, rfl⟩

theorem exists_coeff_valuation_max (p : MvPolynomial (Fin N) K) (hp : p ≠ 0) :
    ∃ d0, p.coeff d0 ≠ 0 ∧ ∀ d, w ((p.coeff d : K) : Ω) ≤ w ((p.coeff d0 : K) : Ω) := by
  obtain ⟨d0, hd0, hmax⟩ := p.support.exists_max_image (fun d => w ((p.coeff d : K) : Ω))
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨d0, (MvPolynomial.mem_support_iff).1 hd0, fun d => ?_⟩
  by_cases hd : d ∈ p.support
  · exact hmax d hd
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp

theorem evalAt_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (p : MvPolynomial (Fin N) K) (h : ∀ d, ((p.coeff d : K) : Ω) ∈ R) :
    evalAt K a p ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) := by
  rw [evalAt, MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun d _ => mul_mem ((le_sup_left : R ≤ _) (h d)) ?_
  exact Subalgebra.prod_mem _ fun i _ =>
    pow_mem ((le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem exists_evalAt_eq_dominant_coeff_mul_unit (hw : HenselianValuations.IsAdmissibleBase k Ω w) (hG : IsGaussTuple w K.val a 1)
    (C' : ValuationChart w K) (p : MvPolynomial (Fin N) K) (d0 : Fin N →₀ ℕ) (hd0 : p.coeff d0 ≠ 0)
    (hmax : ∀ d, w ((p.coeff d : K) : Ω) ≤ w ((p.coeff d0 : K) : Ω))
    (hsee : ∀ d ∈ p.support, C'.IsAdaptedMonomial (((p.coeff d : K) : Ω) / ((p.coeff d0 : K) : Ω))) :
    ∃ U ∈ C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a), w U = 1 ∧ evalAt K a p = ((p.coeff d0 : K) : Ω) * U := by
  set c := p.coeff d0 with hc
  have hc0 : (c : Ω) ≠ 0 := by simpa using hd0
  have hwc : w (c : Ω) ≠ 0 := by simpa using hc0
  have hU : evalAt K a (MvPolynomial.C c⁻¹ * p) ∈ C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) := by
    refine evalAt_mem_sup_adjoin C'.R _ fun d => ?_
    rw [MvPolynomial.coeff_C_mul]
    by_cases hd : d ∈ p.support
    · have hle : w (((p.coeff d : K) : Ω) / c) ≤ 1 := by
        rw [map_div₀]; exact div_le_one_of_le₀ (hmax d) (by positivity)
      convert (hsee d hd).2.1 hle using 1
      push_cast; rw [div_eq_inv_mul]
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]; simp
  refine ⟨evalAt K a (MvPolynomial.C c⁻¹ * p), hU, ?_, ?_⟩
  · refine le_antisymm (valuation_le_one_of_mem_sup_adjoin (fun f hf => C'.valuation_le_one hf)
      (by rintro _ ⟨i, rfl⟩; exact (hG.1 i).le) _ hU) ?_
    have := hG.2 (MvPolynomial.C c⁻¹ * p) d0
    rw [MvPolynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ hd0] at this
    simpa [evalAt] using this
  · rw [evalAt, evalAt, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    simp only [map_inv₀]
    change _ = (c : Ω) * ((c : Ω)⁻¹ * _)
    rw [mul_inv_cancel_left₀ hc0]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
