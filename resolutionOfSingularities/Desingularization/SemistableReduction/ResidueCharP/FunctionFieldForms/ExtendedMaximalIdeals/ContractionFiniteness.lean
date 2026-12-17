import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NoetherianLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ContractionFiniteness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_valuation_pow_div_le_one {c ϖ : g.Eb} (hc : c ≠ 0) (hϖ : g.vE ϖ < 1) : ∃ n : ℕ, g.vE (ϖ ^ n / c) ≤ 1 := by
  have h0 : 0 < g.vE c := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).mpr hc
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 hϖ
  refine ⟨n, ?_⟩
  rw [map_div₀, map_pow]
  exact (div_le_one h0).mpr hn.le

theorem exists_mem_algebraMap_pow_eq_mul (R : Subalgebra g.vE.integer K) {c ϖ : g.Eb} {n : ℕ} (hc : c ≠ 0) (h : g.vE (ϖ ^ n / c) ≤ 1) :
    ∃ x ∈ R, algebraMap g.Eb K (ϖ ^ n) = algebraMap g.Eb K c * x := by
  refine ⟨algebraMap g.Eb K (ϖ ^ n / c), algebraMap_valuedField_mem_subalgebra_of_valuation_le_one R h, ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ hc]

end

theorem contractionFinitelyGenerated_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate.ContractionFinitelyGenerated g.vE := by
  intro K _ _ z ξ hz hξ S hSf hSξ ⟨c, hc0, hc1, hcS⟩
  classical
  obtain ⟨A, hAc, hzA⟩ := hz
  have hzξ : z ≤ ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ
  have hξA := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_trans hzA hξ
  have hc' : algebraMap g.Eb K c ≠ 0 := (map_ne_zero _).mpr hc0
  by_cases hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap g.Eb K g.π)
  · obtain ⟨N, hN⟩ := exists_valuation_pow_div_le_one hc0 g.π_lt
    obtain ⟨x, hx, hxe⟩ := exists_mem_algebraMap_pow_eq_mul ξ hc0 hN
    have hπ0 : algebraMap g.Eb K g.π ≠ 0 := hU.2.1
    have hci : (algebraMap g.Eb K c)⁻¹ ∈ ξ := by
      have e1 : algebraMap g.Eb K c * (x * ((algebraMap g.Eb K g.π)⁻¹) ^ N) = 1 := by
        rw [← mul_assoc, ← hxe, map_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hπ0)]
      rw [← eq_inv_of_mul_eq_one_right e1]
      exact mul_mem hx (pow_mem hU.2.2 N)
    have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ S := by
      have := Submodule.smul_mem (Submodule.span ξ S) (⟨_, hci⟩ : ξ) hcS
      rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hc'] at this
      exact this
    refine ⟨{1}, Set.finite_singleton 1, ?_⟩
    ext f
    constructor
    · rintro ⟨hf, -⟩
      refine Submodule.mem_span_singleton.mpr ⟨⟨f, hf⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    · intro hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
      refine ⟨a.2, ?_⟩
      have := Submodule.smul_mem (Submodule.span ξ S) (⟨a, hzξ a.2⟩ : ξ) h1
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
      exact this
  · have hVξ : IsVertical g ξ := ⟨algebraMap_valuedField_mem_subalgebra_of_valuation_le_one ξ g.π_lt.le, hU⟩
    have hVz : IsVertical g z := ⟨algebraMap_valuedField_mem_subalgebra_of_valuation_le_one z g.π_lt.le, fun h => hU ⟨hzξ h.1, h.2.1, hzξ h.2.2⟩⟩
    obtain ⟨p, hp, rfl⟩ := hzA
    obtain ⟨p', hp', rfl⟩ := hξA
    obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hAc.1 hAc.2.1)
    obtain ⟨La, -, hcha, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hAc.1 0
    obtain ⟨L, hLaL, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected La hSf.toFinset
    have hch : IsChartDefinedOverForm L A := (hasFormMonotone kk g K La L hLaL).1 A hcha
    obtain ⟨hptz, hdn⟩ := formOfVerticalLocalization kk g K L A p hp hch hVz
    obtain ⟨hptξ, -⟩ := formOfVerticalLocalization kk g K L A p' hp' hch hVξ
    have hN : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
      rw [hdn]; exact isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (isNoetherianRing_restrictSubalgebra L A hAc.1 hch)
    have hsub : (hSf.toFinset : Set K) ⊆ L.incl '' Set.univ := fun x hx => by
      obtain ⟨y, hy⟩ := hgen x hx
      exact ⟨y, trivial, hy⟩
    obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp hsub
    have hI' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') S = L.extendIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') (s : Set L.FormField) := by
      rw [FunctionFieldFormOver.extendIdeal, ← Finset.coe_image, hs, hSf.coe_toFinset]
    have hIl : IsIdealDefinedOverForm L _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') S) := hI' ▸ isIdealDefinedOverForm_extendIdeal L _ _
    obtain ⟨n, hn⟩ := exists_valuation_pow_div_le_one hc0 L.lt
    obtain ⟨x, hx, hxe⟩ := exists_mem_algebraMap_pow_eq_mul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') hc0 hn
    have hϖ : algebraMap g.Eb K (L.ϖ ^ n) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') S := by
      rw [hxe, mul_comm]
      have := Submodule.smul_mem (Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') S) (⟨x, hx⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') hcS
      rw [Subalgebra.smul_def, smul_eq_mul] at this
      exact this
    have hsubξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p') S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p' := fun y hy =>
      mem_of_mem_span_of_subset_closed _ _ S (zero_mem _) (fun a ha b hb => add_mem ha hb) (fun r hr a ha => mul_mem hr ha) hSξ y hy
    have h3 := idealFormComapOfPowUniformizerMem kk g K L _ _ hVz hVξ hptz hptξ hzξ _ n hsubξ hIl hϖ
    obtain ⟨T, hTf, -, hT⟩ := exists_finite_span_eq_of_isNoetherianRing L _ hN _ Set.inter_subset_right h3
    refine ⟨T, hTf, ?_⟩
    rw [← hT]
    ext f
    exact and_comm

end Desingularization.SemistableReduction.LevelIdeals
