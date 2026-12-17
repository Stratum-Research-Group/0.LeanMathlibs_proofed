import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
namespace ProductChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_eval_le_one_and_eval_sub_lt_one (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hR : ∀ f ∈ R, ‖f‖ ≤ 1) {N : ℕ} (a v : Fin N → Ω)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hv : ∀ i, ‖v i - a i‖ < 1) (P : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP : ∀ f : R, ‖P f - f‖ < 1)
    (Q : MvPolynomial (Fin N) R) :
    ‖eval₂ (R.val : R →+* Ω) a Q‖ ≤ 1 ∧ ‖eval₂ (P : R →+* Ω) v Q - eval₂ (R.val : R →+* Ω) a Q‖ < 1 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂_C]
    exact ⟨hR _ c.2, hP c⟩
  | add p q hp hq =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    rw [show ∀ x y x' y' : Ω, x + y - (x' + y') = (x - x') + (y - y') from fun _ _ _ _ => by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp.2 hq.2)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    have hvi : ‖v i‖ ≤ 1 := by
      have : v i = (v i - a i) + a i := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv i).le (ha i))
    refine ⟨?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (ha i)
    · rw [show ∀ A A' : Ω, A * v i - A' * a i = (A - A') * v i + A' * (v i - a i) from fun _ _ => by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hvi).trans_lt hp.2
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp.1).trans_lt (hv i)

theorem norm_le_one_of_isGaussTuple {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ ≤ 1 := by
  have h : ‖a i‖₊ = 1 := hG.1 i
  rw [← coe_nnnorm, h]; simp

theorem norm_le_one_of_mem_ring (C : ValuationChart (normValuation Ω) L) : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => by
  have h := MonomialElements.nnnorm_le_one_of_mem_chart_ring C hf
  rw [← coe_nnnorm]; exact_mod_cast h

theorem norm_le_one_of_mem_productChartRing (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (f : Ω) (hf : f ∈ productChartRing C a) : ‖f‖ ≤ 1 := by
  obtain ⟨g, hg, h, -, h1, rfl⟩ := hf
  obtain ⟨Q, rfl⟩ := MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hg
  have e := (norm_eval_le_one_and_eval_sub_lt_one C.R (norm_le_one_of_mem_ring C) a a (norm_le_one_of_isGaussTuple hG) (fun i => by simp) C.R.val
    (fun f => by simp) Q).1
  have hh : ‖h‖₊ = 1 := h1
  rw [norm_div, ← coe_nnnorm h, hh, NNReal.coe_one, div_one]; exact e

theorem exists_productChartRing_hom_extend_near (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP : ∀ f : C.R, ‖P f - f‖ < 1) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π' : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing C a) f) = P f) ∧
      (∀ i (f : productChartRing C a), (f : Ω) = a i → π' f = v i) ∧ ∀ f : productChartRing C a, ‖π' f - (f : Ω)‖ < 1 := by
  set B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_chart_ring C hf
  let ιB : B →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] productChartRing C a := Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B)
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  let φ := MonomialElements.pointOnAdjoin C.R hRL hG P v
  have hφB : ∀ g : B, ‖φ g - (g : Ω)‖ < 1 := by
    intro g
    obtain ⟨Q, hQ⟩ := MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v g Q hQ, hQ]
    exact (norm_eval_le_one_and_eval_sub_lt_one C.R (norm_le_one_of_mem_ring C) a v (norm_le_one_of_isGaussTuple hG) hv P hP Q).2
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have hu : ‖(h : Ω)‖ = 1 := by rw [← coe_nnnorm, h1, NNReal.coe_one]
    rw [e, zero_sub, norm_neg, hu] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.C f) (by simp [MonomialElements.evalAtTuple_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hG P v _ (MvPolynomial.X i) (by simp [MonomialElements.evalAtTuple_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    let gB : B := ⟨g, hg⟩
    let hB : B := ⟨h, hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
    have hfg : (f : Ω) * h = g := by rw [hf, div_mul_cancel₀ _ h0]
    have hfe : f * ιB hB = ιB gB := Subtype.ext hfg
    have hh1 : ‖h‖ = 1 := by have h1' : ‖h‖₊ = 1 := h1; rw [← coe_nnnorm, h1', NNReal.coe_one]
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hh1]; exact ExtensionTransfer.norm_eq_of_norm_sub_lt (by rw [hh1]; exact hφB hB)
    have e1 : φ' f * φ hB = φ gB := by rw [← hφ', ← hφ', ← map_mul]; exact congrArg φ' hfe
    have key : (φ' f - f) * φ hB = (φ gB - g) + (f : Ω) * (h - φ hB) := by
      linear_combination e1 - hfg
    have hn := congrArg norm key
    rw [norm_mul, hφh, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hφB gB) ?_)
    rw [norm_mul]
    have hf1 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_productChartRing C hG f f.2
    exact (mul_le_of_le_one_left (norm_nonneg _) hf1).trans_lt (by rw [norm_sub_rev]; exact hφB hB)

end ProductChartExtension
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
