import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionOfNear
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

theorem mem_ring_of_mem_productChartRing_of_mem_field (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (f : productChartRing C a) (hfL : (f : Ω) ∈ L) : (f : Ω) ∈ C.R := by
  have hf2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := f.2
  obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
  obtain ⟨Qg, rfl⟩ := exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hg
  obtain ⟨Qh, rfl⟩ := exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hh
  have h0 : eval₂ (C.R.val : C.R →+* Ω) a Qh ≠ 0 := by
    intro e
    rw [e, map_zero] at h1
    exact zero_ne_one h1
  let ι : C.R →+* L := (C.R.val : C.R →+* Ω).codRestrict L.toSubfield fun r => mem_of_mem_chart_ring C r.2
  have eι : (L.val : L →+* Ω).comp ι = C.R.val := RingHom.ext fun _ => rfl
  let fL : L := ⟨f, hfL⟩
  let Q' : MvPolynomial (Fin N) L :=
    MvPolynomial.C fL * MvPolynomial.map ι Qh - MvPolynomial.map ι Qg
  have hev : eval₂ (L.val : L →+* Ω) a Q' = 0 := by
    simp only [Q', eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eι]
    show (f : Ω) * _ - _ = 0
    rw [hf, div_mul_cancel₀ _ h0, sub_self]
  have hco : ∀ d, (f : Ω) * ((Qh.coeff d : C.R) : Ω) = ((Qg.coeff d : C.R) : Ω) := by
    intro d
    have h2 := hG.2 Q' d
    rw [hev, map_zero] at h2
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, nonpos_iff_eq_zero,
      map_eq_zero] at h2
    have h3 : ((Q'.coeff d : L) : Ω) = 0 := by rw [h2]; rfl
    simp only [Q', AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, coeff_map] at h3
    have h4 : (f : Ω) * ((Qh.coeff d : C.R) : Ω) - ((Qg.coeff d : C.R) : Ω) = 0 := h3
    exact sub_eq_zero.1 h4
  have hex : ∃ d, ‖((Qh.coeff d : C.R) : Ω)‖₊ = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ d, ‖((Qh.coeff d : C.R) : Ω)‖ < 1 := fun d => by
      have hle := nnnorm_le_one_of_mem_chart_ring C (Qh.coeff d).2
      have : ‖((Qh.coeff d : C.R) : Ω)‖₊ < 1 := lt_of_le_of_ne hle (hne d)
      exact_mod_cast this
    have ha : ∀ i, ‖a i‖ = 1 := fun i => by
      have := hG.1 i
      rw [normValuation_eq_nnnorm] at this
      rw [← coe_nnnorm, this]
      rfl
    have hlt2 : ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖ < 1 := by
      rw [eval₂_eq']
      refine norm_sum_lt_one _ _ fun d _ => ?_
      rw [norm_mul, norm_prod]
      simp only [norm_pow, ha, one_pow, Finset.prod_const_one, mul_one]
      exact hlt d
    have h4 : ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖ = 1 := by
      rw [← coe_nnnorm, show ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖₊ = 1 from h1]
      rfl
    linarith
  obtain ⟨d, hd⟩ := hex
  have hc0 : ((Qh.coeff d : C.R) : Ω) ≠ 0 := by
    intro e
    rw [e, nnnorm_zero] at hd
    exact zero_ne_one hd
  have : (f : Ω) = ((Qg.coeff d : C.R) : Ω) * ((Qh.coeff d : C.R) : Ω)⁻¹ := by
    rw [← hco d, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  rw [this]
  exact mul_mem (Qg.coeff d).2 (inv_mem_chart_ring_of_norm_eq_one C (Qh.coeff d).2 hd)

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
