import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ValuationApproximation.MemIdealSpanOverBase
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace ChartRefinement

theorem valuation_le_one_of_mem_ring_sup_adjoin {K : IntermediateField k Ω} (C : ValuationChart w K) {θ : Ω} (hθ : w θ ≤ 1) :
    ∀ f ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ}), w f ≤ 1 :=
  valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_sup_adjoin (fun f hf => C.valuation_le_one hf) (by simpa using hθ))

theorem ring_le_ring_sup_adjoin {K : IntermediateField k Ω} (C : ValuationChart w K) (θ : Ω) :
    C.R ≤ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) :=
  le_sup_left.trans (le_centerSubalgebra _)

theorem mem_ring_sup_adjoin_self {K : IntermediateField k Ω} (C : ValuationChart w K) (θ : Ω) :
    θ ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) :=
  le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin rfl))

end ChartRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ChartRefinement

theorem chartExtendsAlongHenselRoot_of_chartRingsNormal (hE : ChartExtendsSameResidue k Ω w) (hN : ChartRingsNormal k Ω w) : ChartExtendsAlongHenselRoot k Ω w := by
  intro K K' C G θ₀ θ hK' h
  have hCle : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hθ1 : w θ ≤ 1 := h.valuation_le_one hCle
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) with hR'
  have hR'1 : ∀ f ∈ R', w f ≤ 1 := valuation_le_one_of_mem_ring_sup_adjoin C hθ1
  have hRR' : C.R ≤ R' := ring_le_ring_sup_adjoin C θ
  have hθR' : θ ∈ R' := mem_ring_sup_adjoin_self C θ
  have himm := h.isImmediate_sup_adjoin hCle (fun f hf => C.mem_field_of_mem_ring hf)
  have hRS := IsImmediate.sameRationalRankResidueTrdeg (le_sup_left : K ≤ K ⊔ k⟮θ⟯) himm
  obtain ⟨C', hC'R, hxy, hW, hπ⟩ : ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParameters C.x C.y ∧ C'.HasResidueCoordinates C.W ∧
      C'.HasPiAndComplementaryParameter C.π C.x0 := by
    have hθ₀ : θ₀ ∈ C.R := h.2.2.1
    have hsm : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact h.2.2.2.2.2
    obtain ⟨e, heR, he1, hGe⟩ := h.exists_eval_eq_sub_mul_unit (R := R') hRR' hR'1 hθR' (hRR' hθ₀) hsm
    have hEvalMem : G.eval θ₀ ∈ C.R := eval_mem_of_coeff_mem h.2.1 hθ₀
    have hG1 : w (G.eval θ₀) < 1 := by rw [hGe, map_mul, he1, mul_one]; exact hsm
    have hGI : MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators C.x0 C.x C.y) (G.eval θ₀) :=
      Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.mono hRR' (C.memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators hEvalMem hG1)
    have he0 : e ≠ 0 := by rintro rfl; simp at he1
    have hinv : -e⁻¹ ∈ R' := neg_mem (inv_mem_centerSubalgebra heR he1)
    have hθθ₀ : θ - θ₀ = -e⁻¹ * G.eval θ₀ := by rw [hGe]; field_simp; ring
    subst hK'
    exact hE K (K ⊔ k⟮θ⟯) C {θ} C.r C.c C.π C.x0 C.x C.y R' (by rw [Finset.coe_singleton])
      (by rw [Finset.coe_singleton]) (by simpa using hθ1) C.pi_ne C.pi_lt C.prod_eq
      ⟨hRR' C.x0_mem.1, C.x0_mem.2⟩ (fun i => ⟨hRR' (C.x_mem i).1, (C.x_mem i).2⟩)
      (fun j => ⟨hRR' (C.y_mem j).1, (C.y_mem j).2⟩)
      (by
        intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ⟨θ₀, hθ₀, by rw [hθθ₀]; exact Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.mul_left hinv hGI⟩)
      (fun i => Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.generator i) C.valIndep (C.r_eq.trans hRS.1) (C.s_eq.trans hRS.2)
      (C.dim_eq.trans (h.trdeg_eq_trdeg_sup_adjoin (fun f hf => C.mem_field_of_mem_ring hf)))
  have hR'' : C.R ≤ C'.R := hC'R ▸ hRR'
  have hx : ∀ i, C'.IsMonomial (C.x i) := fun i =>
    hxy.isMonomial_iff.2 ⟨1, one_ne_zero, 1, C'.R.one_mem, map_one w, Pi.single i 1, by
      rw [laurentMonomial_single, map_one, one_mul, one_mul]⟩
  refine ⟨C', hC'R, hxy, hW, hπ, ?_, fun f hf => hf.of_ring_le hR'' hx, ?_, ?_⟩
  · intro f hfK
    refine ⟨fun hf => ?_, fun hf => hR'' hf⟩
    rw [hC'R] at hf
    have hc : ∀ i, ((_root_.minpoly K θ).coeff i : Ω) ∈ C.R := fun i =>
      hN K C _ ((_root_.minpoly K θ).coeff i).2
        (h.minpoly_coeff_isIntegral (fun f hf => C.mem_field_of_mem_ring hf) i)
    obtain ⟨h', -⟩ := h.isHenselRoot_minpoly_and_exists_unit (fun f hf => C.mem_field_of_mem_ring hf) le_rfl hCle hc
    have := h'.mem_of_mem_adjoin (fun f hf => C.mem_field_of_mem_ring hf) hCle (natDegree_map_le) hfK hf
    rwa [C.centerSubalgebra_ring] at this
  · rintro f ⟨ϖ, hϖ, g, hg, rfl⟩
    exact ⟨ϖ, hϖ, g, hR'' hg, rfl⟩
  · intro A hA
    have h1 : A ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤ C'.R := by
      rw [hC'R]
      exact sup_le (hA.1.trans hRR') (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθR'))
    obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_mem_iff_hasMonomialDenominator (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})
    have hle : C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤ D :=
      sup_le (fun g hg => (hD g).2 (ValuationChart.HasMonomialDenominator.of_ring_le hR'' hx le_sup_left (hA.2 g hg)))
        (Algebra.adjoin_le (Set.singleton_subset_iff.2
          (hAD ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin rfl)))))
    exact C'.hasMonomialDenominatorsOver_of_eq_centerSubalgebra hC'R h1 fun g hg => (hD g).1 (hle hg)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
