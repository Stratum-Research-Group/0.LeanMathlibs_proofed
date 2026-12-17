import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EvalAtTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_apply_centerSubalgebra_eq_one_of_nnnorm_eq_one (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (π : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1)
    (h : Ω) (hh : h ∈ B) (h1 : ‖h‖₊ = 1) : ‖π ⟨h, le_centerSubalgebra B hh⟩‖ = 1 := by
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : h⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) B := ⟨1, one_mem _, h, hh, h1, by simp⟩
  have hm : (⟨h, le_centerSubalgebra B hh⟩ : localizationAtCenterSubalgebra (normValuation Ω) B) * ⟨h⁻¹, hi⟩ = 1 := Subtype.ext (by simp [h0])
  have e := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at e
  nlinarith [hπ ⟨h, le_centerSubalgebra B hh⟩, hπ ⟨h⁻¹, hi⟩, norm_nonneg (π ⟨h, le_centerSubalgebra B hh⟩), norm_nonneg (π ⟨h⁻¹, hi⟩)]

theorem exists_extend_productChartRing_of_norm_sub_lt_one (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (π : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1)
    (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP : ∀ f : C.R, ‖P f - π (Subalgebra.inclusion (chart_ring_le_productChartRing C a) f)‖ < 1) :
    ∃ π' : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (chart_ring_le_productChartRing C a) f) = P f) ∧
      (∀ i (f : productChartRing C a), (f : Ω) = a i → π' f = π f) ∧ ∀ f, ‖π' f - π f‖ < 1 := by
  set B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => mem_of_mem_chart_ring C hf
  let ιB : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] productChartRing C a := Subalgebra.inclusion (le_centerSubalgebra B)
  let ιR : C.R →+* productChartRing C a := (Subalgebra.inclusion (chart_ring_le_productChartRing C a)).toRingHom
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  let aR : Fin N → productChartRing C a := fun i => ⟨a i, le_centerSubalgebra B (haB i)⟩
  let v : Fin N → Ω := fun i => π (aR i)
  have hv : ∀ i, ‖v i‖ ≤ 1 := fun i => hπ _
  let φ := pointOnAdjoin C.R hRL hG P v
  have hπQ : ∀ (Q : MvPolynomial (Fin N) C.R) (g : productChartRing C a), (g : Ω) = evalAtTuple C.R a Q →
      π g = eval₂ ((π : productChartRing C a →+* Ω).comp ιR) v Q := by
    intro Q g hg
    have e1 : g = eval₂ ιR aR Q := by
      apply Subtype.ext
      rw [hg, evalAtTuple_apply]
      exact (MvPolynomial.eval₂_comp_left ((productChartRing C a).val : productChartRing C a →+* Ω) ιR aR Q).symm
    rw [e1]
    exact MvPolynomial.eval₂_comp_left (π : productChartRing C a →+* Ω) ιR aR Q
  have hdiff : ∀ Q : MvPolynomial (Fin N) C.R,
      ‖eval₂ (P : C.R →+* Ω) v Q - eval₂ ((π : productChartRing C a →+* Ω).comp ιR) v Q‖ < 1 := by
    intro Q
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    refine norm_sum_lt_one _ _ fun d _ => ?_
    rw [← sub_mul, norm_mul]
    have hpr : ‖∏ i, v i ^ d i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv i)
    refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans_lt ?_
    exact hP (Q.coeff d)
  have hφB : ∀ g : B, ‖φ g - π (ιB g)‖ < 1 := by
    intro g
    obtain ⟨Q, hQ⟩ := exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a g.2
    rw [pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v g Q hQ, hπQ Q (ιB g) hQ]
    exact hdiff Q
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have hu : ‖π (ιB h)‖ = 1 := norm_apply_centerSubalgebra_eq_one_of_nnnorm_eq_one B π hπ h h.2 h1
    rw [e, zero_sub, norm_neg, hu] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ', hφ'⟩ := exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (chart_ring_le_productChartRing C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.C f) (by simp [evalAtTuple_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.X i) (by simp [evalAtTuple_apply]), eval₂_X]
    rfl
  · have hf2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    let gB : B := ⟨g, hg⟩
    let hB : B := ⟨h, hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
    have hfe : f * ιB hB = ιB gB := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hπh : ‖π (ιB hB)‖ = 1 := norm_apply_centerSubalgebra_eq_one_of_nnnorm_eq_one B π hπ h hh h1
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hπh]; exact ExtensionTransfer.norm_eq_of_norm_sub_lt (by rw [hπh]; exact hφB hB)
    have e1 : φ' f * φ hB = φ gB := by rw [← hφ', ← hφ', ← map_mul]; exact congrArg φ' hfe
    have e2 : π f * π (ιB hB) = π (ιB gB) := by rw [← map_mul, hfe]
    have key : (φ' f - π f) * (φ hB * π (ιB hB)) =
        (φ gB - π (ιB gB)) * π (ιB hB) + π (ιB gB) * (π (ιB hB) - φ hB) := by
      linear_combination (π (ιB hB)) * e1 - (φ hB) * e2
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, hφh, hπh, mul_one, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hπh, mul_one]; exact hφB gB
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hπ _)).trans_lt (by rw [norm_sub_rev]; exact hφB hB)

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
