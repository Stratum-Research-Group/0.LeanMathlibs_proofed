import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChartLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_powIdeal_pullback_eq_span_pow_mul (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J J' : IdealSheaf k K}
    {A : Subalgebra k K} (hAX : spec A ⊆ X) {S : Set K} (hGen : IsGeneratedOn A J S) {s' : K} (hs' : s' ∈ S)
    (h0' : s' ≠ 0) {T' : Set K} (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = spanIn R T') {R' : Subalgebra k K}
    (hR' : R' ∈ spec (normalizedBlowupChart A S s')) (d : ℕ) :
    mulIdeal (powIdeal (pullback X J) d) J' R' = ((span R' {s' ^ d} * span R' T' : Submodule R' K) : Set K) := by
  have hBR := le_of_mem_spec hB hR'
  have hl := isLocalSubalgebra_of_mem_spec hB hR'
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre hl ((le_normalizedBlowupChart A S s').trans hBR)
  have hpull : pullback X J R' = spanIn R' (J R₀) := hI.pull_at hX (hAX hR₀) hl hdom
  have hS : span R' S = span R' {s'} := by
    refine le_antisymm (span_le.2 fun f hf => ?_) (span_mono (Set.singleton_subset_iff.2 hs'))
    refine mem_span_singleton.2 ⟨⟨f / s', hBR (div_mem_normalizedBlowupChart A s' hf)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f / s' * s' = f
    field_simp
  have hP : span R' (pullback X J R') = span R' {s'} := by
    rw [hpull, hGen.2 R₀ hR₀]
    unfold spanIn
    rw [span_coe_eq, span_span_of_le hdom.1, hS]
  rw [mulIdeal_eq_span_mul, powIdeal_eq_span_pow, span_coe_eq, hP, span_singleton_pow, hT' R' hR']
  unfold spanIn
  rw [span_coe_eq]

theorem exists_pow_mul_mem_extendFromOpen (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J J' : IdealSheaf k K}
    {A : Subalgebra k K} (hA : IsAffineChart A) (hAX : spec A ⊆ X) {S : Set K} (hSf : S.Finite) (hGen : IsGeneratedOn A J S)
    (T : K → Set K) (hTs : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s')
    (hTg : ∀ s' ∈ S, s' ≠ 0 → ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = spanIn R (T s'))
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) {t : K} (ht : t ∈ T s) :
    ∃ n, ∀ d ≥ n, ∀ R ∈ spec A, s ^ d * t ∈ extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J') R := by
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s' m => s' ≠ 0 → (s / s') ^ m * t ∈ spanIn (normalizedBlowupChart A S s') (T s')) hSf
    (fun s' hs' => by
      by_cases h0' : s' = 0
      · exact ⟨0, fun _ _ h => absurd h0' h⟩
      · obtain ⟨n, hn⟩ := exists_div_pow_mul_mem_spanIn hB hN hA hSf hGen.1 hs hs' h0 h0' (hTg s hs h0) (hTg s' hs' h0') ht
        exact ⟨n, fun m hm _ => hn m hm⟩)
  refine ⟨n, fun d hd R hR => ⟨le_of_mem_spec hB hR (pow_mul_mem_of_forall_div_pow_mul_mem_spanIn hB hA hSf hGen.1 hs h0 T hTs
    fun s' hs' h0' => hn d hd s' hs' h0'), fun R' hR' hRR' => ?_⟩⟩
  obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX hAX hGen).1 ⟨hR', (le_of_mem_spec hB hR).trans hRR'⟩
  rw [mulIdeal_powIdeal_pullback_eq_span_pow_mul hB hI hX hAX hGen hs' h0' (hTg s' hs' h0') hR's d]
  have e : s ^ d * t = s' ^ d * ((s / s') ^ d * t) := by
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_mem_mul (mem_span_singleton_self _)
    (mem_spanIn_of_le (le_of_mem_spec hB hR's) (hn d hd s' hs' h0'))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul
