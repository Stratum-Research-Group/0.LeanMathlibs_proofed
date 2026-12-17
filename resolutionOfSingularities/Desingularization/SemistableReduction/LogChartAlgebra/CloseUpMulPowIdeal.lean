import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartDiv
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_powIdeal_eq_span_pow_mul_on_chart (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    {A : Subalgebra k K} (hAX : Desingularization.LogRegularModels.spec A ⊆ X) {S : Set K} (hGen : IsGeneratedOn A J S) {s' : K} (hs' : s' ∈ S)
    (h0' : s' ≠ 0) {T' : Set K} (hT' : ∀ R ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s'), J' R = Desingularization.LogRegularModels.spanIn R T') {R' : Subalgebra k K}
    (hR' : R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s')) (d : ℕ) :
    mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R' = ((span R' {s' ^ d} * span R' T' : Submodule R' K) : Set K) := by
  have hBR := le_of_mem_spec hB hR'
  have hl := isLocalSubalgebra_of_mem_spec hB hR'
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre hl ((le_normalizedBlowupChart A S s').trans hBR)
  have hpull : Desingularization.LogRegularModels.pullback X J R' = Desingularization.LogRegularModels.spanIn R' (J R₀) := hI.pull_at hX (hAX hR₀) hl hdom
  have hS : span R' S = span R' {s'} := by
    refine le_antisymm (span_le.2 fun f hf => ?_) (span_mono (Set.singleton_subset_iff.2 hs'))
    refine mem_span_singleton.2 ⟨⟨f / s', hBR (div_mem_normalizedBlowupChart A s' hf)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f / s' * s' = f
    field_simp
  have hP : span R' (Desingularization.LogRegularModels.pullback X J R') = span R' {s'} := by
    rw [hpull, hGen.2 R₀ hR₀]; unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_eq, span_coe_span_of_le hdom.1, hS]
  rw [mulIdeal_eq_span_mul, powIdeal_eq_span_pow, span_coe_eq, hP, span_singleton_pow, hT' R' hR']
  unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_eq]

theorem eventually_pow_mul_mem_closeUp_mulIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAX : Desingularization.LogRegularModels.spec A ⊆ X) {S : Set K} (hSf : S.Finite) (hGen : IsGeneratedOn A J S)
    (T : K → Set K) (hTs : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s')
    (hTg : ∀ s' ∈ S, s' ≠ 0 → ∀ R ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s'), J' R = Desingularization.LogRegularModels.spanIn R (T s'))
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) {t : K} (ht : t ∈ T s) :
    ∃ n, ∀ d ≥ n, ∀ R ∈ Desingularization.LogRegularModels.spec A, s ^ d * t ∈ Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J') R := by
  obtain ⟨n, hn⟩ := eventually_forall_of_finite (P := fun s' m => s' ≠ 0 → (s / s') ^ m * t ∈ Desingularization.LogRegularModels.spanIn (normalizedBlowupChart A S s') (T s')) hSf
    (fun s' hs' => by
      by_cases h0' : s' = 0
      · exact ⟨0, fun _ _ h => absurd h0' h⟩
      · obtain ⟨n, hn⟩ := eventually_div_pow_mul_mem_spanIn_chart hB hN hA hSf hGen.1 hs hs' h0 h0' (hTg s hs h0) (hTg s' hs' h0') ht
        exact ⟨n, fun m hm _ => hn m hm⟩)
  refine ⟨n, fun d hd R hR => ⟨le_of_mem_spec hB hR (pow_mul_mem_of_forall_mem_spanIn_chart hB hA hSf hGen.1 hs h0 T hTs
    fun s' hs' h0' => hn d hd s' hs' h0'), fun R' hR' hRR' => ?_⟩⟩
  obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX hAX hGen).1 ⟨hR', (le_of_mem_spec hB hR).trans hRR'⟩
  rw [mulIdeal_powIdeal_eq_span_pow_mul_on_chart hB hI hX hAX hGen hs' h0' (hTg s' hs' h0') hR's d]
  have e : s ^ d * t = s' ^ d * ((s / s') ^ d * t) := by rw [div_pow]; field_simp
  rw [e]
  exact mul_mem_mul (mem_span_singleton_self _)
    (mem_spanIn_of_le (le_of_mem_spec hB hR's) (hn d hd s' hs' h0'))

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp
