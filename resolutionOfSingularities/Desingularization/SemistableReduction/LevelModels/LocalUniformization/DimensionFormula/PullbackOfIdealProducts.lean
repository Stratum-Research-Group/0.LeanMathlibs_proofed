import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem idealMul_idealPow_pullback_eq_span_pow_mul (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J J' : IdealSheaf vk K}
    {A : Subalgebra vk.integer K} (hAX : spec A ⊆ X) {S : Set K} (hGen : IsGeneratedOn A J S) {s' : K} (hs' : s' ∈ S)
    (h0' : s' ≠ 0) {T' : Set K} (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T') {R' : Subalgebra vk.integer K}
    (hR' : R' ∈ spec (normalizedBlowupChart A S s')) (d : ℕ) :
    idealMul (idealPow (pullback X J) d) J' R' = ((Submodule.span R' {s' ^ d} * Submodule.span R' T' : Submodule R' K) : Set K) := by
  have hBR := le_of_mem_spec hB hR'
  have hl := isLocalSubalgebra_of_mem_spec hB hR'
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre hl ((le_normalizedBlowupChart A S s').trans hBR)
  have hpull : pullback X J R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (J R₀) := hI.pull_at hX (hAX hR₀) hl hdom
  have hS : Submodule.span R' S = Submodule.span R' {s'} := by
    refine le_antisymm (span_le.2 fun f hf => ?_) (span_mono (Set.singleton_subset_iff.2 hs'))
    refine mem_span_singleton.2 ⟨⟨f / s', hBR (div_mem_normalizedBlowupChart A s' hf)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f / s' * s' = f
    field_simp
  have hP : Submodule.span R' (pullback X J R') = Submodule.span R' {s'} := by
    rw [hpull, hGen.2 R₀ hR₀]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_coe_eq_self, span_span_of_le hdom.1, hS]
  rw [idealMul_eq_span_mul, idealPow_eq_span_pow, span_coe_eq_self, hP, span_singleton_pow, hT' R' hR']
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_coe_eq_self]

theorem eventually_pow_mul_mem_extendFrom (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J J' : IdealSheaf vk K}
    {A : Subalgebra vk.integer K} (hA : IsAffineChart A) (hAX : spec A ⊆ X) {S : Set K} (hSf : S.Finite) (hGen : IsGeneratedOn A J S)
    (T : K → Set K) (hTs : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s')
    (hTg : ∀ s' ∈ S, s' ≠ 0 → ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (T s'))
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) {t : K} (ht : t ∈ T s) :
    ∃ n, ∀ d ≥ n, ∀ R ∈ spec A, s ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R := by
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s' m => s' ≠ 0 → (s / s') ^ m * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (normalizedBlowupChart A S s') (T s')) hSf
    (fun s' hs' => by
      by_cases h0' : s' = 0
      · exact ⟨0, fun _ _ h => absurd h0' h⟩
      · obtain ⟨n, hn⟩ := eventually_div_pow_mul_mem_span hB hN hA hSf hGen.1 hs hs' h0 h0' (hTg s hs h0) (hTg s' hs' h0') ht
        exact ⟨n, fun m hm _ => hn m hm⟩)
  refine ⟨n, fun d hd R hR => ⟨le_of_mem_spec hB hR (pow_mul_mem_of_forall_div_pow_mul_mem_span hB hA hSf hGen.1 hs h0 T hTs
    fun s' hs' h0' => hn d hd s' hs' h0'), fun R' hR' hRR' => ?_⟩⟩
  obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX hAX hGen).1 ⟨hR', (le_of_mem_spec hB hR).trans hRR'⟩
  rw [idealMul_idealPow_pullback_eq_span_pow_mul hB hI hX hAX hGen hs' h0' (hTg s' hs' h0') hR's d]
  have e : s ^ d * t = s' ^ d * ((s / s') ^ d * t) := by rw [div_pow]; field_simp
  rw [e]
  exact mul_mem_mul (mem_span_singleton_self _)
    (mem_span_of_le (le_of_mem_spec hB hR's) (hn d hd s' hs' h0'))

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
