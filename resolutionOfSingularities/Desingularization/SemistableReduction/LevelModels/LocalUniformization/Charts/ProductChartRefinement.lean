import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem zpow_mem_of_inv_mem {R : Subalgebra (groundValuationRing k w) Ω} {e : Ω} (he : e ∈ R) (hi : e⁻¹ ∈ R) (n : ℤ) : e ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem he _
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem isDualDerivationBasis_comp_of_const_mul {L : IntermediateField k Ω} {C' C'' : ValuationChart w L} (E : C'.CoordinateIndex ≃ C''.CoordinateIndex)
    (γ : C'.CoordinateIndex → k) (hγ : ∀ j, γ j ≠ 0)
    (ht : ∀ j, C'.coord j = algebraMap k Ω (γ j) * C''.coord (E j))
    (hnu : ∀ j, C'.logScale j = algebraMap k Ω (γ j) * C''.logScale (E j))
    {d : C''.CoordinateIndex → Derivation k L Ω} (hd : C''.IsDualDerivationBasis d) : C'.IsDualDerivationBasis (fun i => d (E i)) := by
  intro i j f hf
  set f'' : L := (γ j)⁻¹ • f with hf''def
  have hfe : f = γ j • f'' := by rw [hf''def, smul_smul, mul_inv_cancel₀ (hγ j), one_smul]
  have hf'' : (f'' : Ω) = C''.coord (E j) := by
    rw [hf''def, IntermediateField.coe_smul, hf, ht j, Algebra.smul_def, map_inv₀,
      inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 (hγ j))]
  rw [hfe, Derivation.map_smul, hd _ _ _ hf'']
  by_cases hij : i = j
  · subst hij; simp [hnu i, Algebra.smul_def]
  · have : E i ≠ E j := fun h => hij (E.injective h)
    simp [this, hij]

theorem isProductChart_of_isRefinedBy_const_mul {K L : IntermediateField k Ω} {C : ValuationChart w K} {a : Ω} {C' C'' : ValuationChart w L}
    (hP : IsProductChart C a C') (hLE : C'.IsRefinedBy C'') (E : C'.CoordinateIndex ≃ C''.CoordinateIndex) (γ : C'.CoordinateIndex → k) (hγ : ∀ j, γ j ≠ 0)
    (ht : ∀ j, C'.coord j = algebraMap k Ω (γ j) * C''.coord (E j))
    (hnu : ∀ j, C'.logScale j = algebraMap k Ω (γ j) * C''.logScale (E j)) : IsProductChart C a C'' := by
  obtain ⟨hR, ha, hx, hden, e, he⟩ := hP
  refine ⟨hR.trans hLE.ring_le, hLE.isMonomial ha, fun i => hLE.isMonomial (hx i), fun A hA f hf => ?_, e.trans E, fun d hd τ hτ => ?_⟩
  · exact ValuationChart.HasMonomialDenominator.trans (fun g hg => ValuationChart.HasMonomialDenominator.of_ring_le hLE.ring_le hLE.2 le_rfl (hden A hA g hg)) (hLE.1.2 f hf)
  · exact he (fun i => d (E i)) (isDualDerivationBasis_comp_of_const_mul E γ hγ ht hnu hd) τ hτ

theorem isProductChart_of_isRefinedBy_boundaryCoord {K L : IntermediateField k Ω} {C : ValuationChart w K} {a : Ω} {C' C'' : ValuationChart w L}
    (hP : IsProductChart C a C') (hLE : C'.IsRefinedBy C'') (e : Fin C'.r ≃ Fin C''.r) (γ : Fin C'.r → k)
    (hγ : ∀ i, γ i ≠ 0 ∧ w (algebraMap k Ω (γ i)) ≤ 1 ∧ C'.x i = algebraMap k Ω (γ i) * C''.x (e i))
    (hxy : C''.HasParameters C''.x C'.y) (hW : C''.HasResidueCoordinates C'.W) : IsProductChart C a C'' := by
  obtain ⟨-, hc, -, hy⟩ := hxy
  obtain ⟨hs, hWe⟩ := hW
  refine isProductChart_of_isRefinedBy_const_mul hP hLE (Equiv.sumCongr e (Equiv.sumCongr (finCongr hc.symm) (finCongr hs.symm)))
    (Sum.elim γ fun _ => 1) (by rintro (i | j); exacts [(hγ i).1, one_ne_zero]) ?_ ?_
  · rintro (i | j | l)
    · simp [ValuationChart.coord, (hγ i).2.2]
    · simp [ValuationChart.coord, hy]
    · simp [ValuationChart.coord, hWe]
  · rintro (i | j | l)
    · simp [ValuationChart.logScale, (hγ i).2.2]
    · simp [ValuationChart.logScale]
    · simp [ValuationChart.logScale]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
