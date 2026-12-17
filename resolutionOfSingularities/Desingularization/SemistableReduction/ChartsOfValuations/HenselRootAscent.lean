import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]

namespace ChartEnlargement

theorem valuation_le_one_of_mem_localizationAtCenterSubalgebra_sup (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {K : IntermediateField k Ω}
    (C : MonomialChart w K) {θ : Ω} (hθ : w θ ≤ 1) :
    ∀ f ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}), w f ≤ 1 :=
  valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin hw (fun f hf => C.valuation_le_one hf) (by simpa using hθ))

theorem localRing_le_localizationAtCenterSubalgebra_sup {K : IntermediateField k Ω} (C : MonomialChart w K) (θ : Ω) :
    C.R ≤ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) :=
  le_sup_left.trans (le_localizationAtCenterSubalgebra _)

theorem mem_localizationAtCenterSubalgebra_sup_adjoin_self {K : IntermediateField k Ω} (C : MonomialChart w K) (θ : Ω) :
    θ ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) :=
  le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k {θ} ≤ _) (Algebra.subset_adjoin rfl))

end ChartEnlargement
open Desingularization.SemistableReduction.Charts.ChartEnlargement

theorem existsChartOfAdjoinHenselRoot_of_chartsIntegrallyClosed (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hE : ChartExtendsSameResidueField k Ω w)
    (hN : ChartsIntegrallyClosed k Ω w) : ExistsChartOfAdjoinHenselRoot k Ω w := by
  intro K K' C G θ₀ θ hK' h
  have hCle : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hCK : C.R ≤ K.toSubalgebra := fun f hf => C.mem_field_of_mem_localRing hf
  have hθ1 : w θ ≤ 1 := h.valuation_le_one hCle
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) with hR'
  have hR'1 : ∀ f ∈ R', w f ≤ 1 := valuation_le_one_of_mem_localizationAtCenterSubalgebra_sup hw C hθ1
  have hRR' : C.R ≤ R' := localRing_le_localizationAtCenterSubalgebra_sup C θ
  have hθR' : θ ∈ R' := mem_localizationAtCenterSubalgebra_sup_adjoin_self C θ
  have himm := h.isImmediate_sup_adjoin hCle hCK
  have hRS := IsImmediate.sameRatRankResTrdeg hw (le_sup_left : K ≤ K ⊔ k⟮θ⟯) himm
  obtain ⟨C', hC'R, hxy, hW⟩ : ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasParameters C.x C.y ∧ C'.HasResidueCoords C.W := by
    have hθ₀ : θ₀ ∈ C.R := h.2.2.1
    have hsm : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact h.2.2.2.2.2
    obtain ⟨e, heR, he1, hGe⟩ := h.exists_unit_eval_eq_sub_mul (R := R') hRR' hR'1 hθR' (hRR' hθ₀) hsm
    have hGR : G.eval θ₀ ∈ C.R := eval_mem h.2.1 hθ₀
    have hG1 : w (G.eval θ₀) < 1 := by rw [hGe, map_mul, he1, mul_one]; exact hsm
    have hGI : MemIdealSpan R' C.params (G.eval θ₀) := (C.memIdealSpan_params hGR hG1).mono hRR'
    have he0 : e ≠ 0 := by rintro rfl; simp at he1
    have hinv : -e⁻¹ ∈ R' := neg_mem (inv_mem_localizationAtCenterSubalgebra heR he1)
    have hθθ₀ : θ - θ₀ = -e⁻¹ * G.eval θ₀ := by rw [hGe]; field_simp; ring
    subst hK'
    have := hE K (K ⊔ k⟮θ⟯) C {θ} C.r C.c C.x C.y R' (by rw [Finset.coe_singleton])
      (by rw [Finset.coe_singleton]) (by simpa using hθ1) (fun i => ⟨hRR' (C.x_mem i).1, (C.x_mem i).2⟩)
      (fun j => ⟨hRR' (C.y_mem j).1, (C.y_mem j).2⟩)
      (by
        intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ⟨θ₀, hθ₀, by rw [hθθ₀]; exact hGI.mul_left hinv⟩)
      (fun i => MemIdealSpan.self i) C.valIndep (C.r_eq.trans hRS.1) (C.s_eq.trans hRS.2)
      (C.dim_eq.trans (h.trdeg_eq_trdeg_sup_adjoin hCK))
    exact this
  have hR'' : C.R ≤ C'.R := hC'R ▸ hRR'
  have hx : ∀ i, C'.IsMonomial (C.x i) := fun i =>
    hxy.isMonomial_iff.2 ⟨1, C'.R.one_mem, map_one w, Pi.single i 1, by rw [laurentMonomial_single, one_mul]⟩
  refine ⟨C', hC'R, hxy, hW, ?_, fun f hf => hf.of_localRing_le hR'' hx, fun f hf => hxy.isMultipleOfFullMonomial_iff.2 (hR'' hf), ?_⟩
  · intro f hfK
    refine ⟨fun hf => ?_, fun hf => hR'' hf⟩
    rw [hC'R] at hf
    have hc : ∀ i, ((_root_.minpoly K θ).coeff i : Ω) ∈ C.R := fun i =>
      hN K C _ ((_root_.minpoly K θ).coeff i).2 (h.isIntegral_minpoly_coeff hCK i)
    obtain ⟨h', -⟩ := h.isHenselianRoot_minpoly hCK le_rfl hCle hc
    have := h'.mem_localizationAtCenterSubalgebra_of_mem_sup_adjoin hCK hCle (natDegree_map_le) hfK hf
    rwa [C.localizationAtCenterSubalgebra_localRing] at this
  · intro A hA
    have h1 : A ⊔ Algebra.adjoin k {θ} ≤ C'.R := by
      rw [hC'R]
      exact sup_le (hA.1.trans hRR') (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθR'))
    obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff (A ⊔ Algebra.adjoin k {θ})
    have hle : C.R ⊔ Algebra.adjoin k {θ} ≤ D :=
      sup_le (fun g hg => (hD g).2 (MonomialChart.HasMonomialDenominator.of_localRing_le hR'' hx le_sup_left (hA.2 g hg)))
        (Algebra.adjoin_le (Set.singleton_subset_iff.2
          (hAD ((le_sup_right : Algebra.adjoin k {θ} ≤ _) (Algebra.subset_adjoin rfl)))))
    exact C'.hasMonomialDenominatorsOver_of_localRing_eq hC'R h1 fun g hg => (hD g).1 (hle hg)

end Desingularization.SemistableReduction.Charts
