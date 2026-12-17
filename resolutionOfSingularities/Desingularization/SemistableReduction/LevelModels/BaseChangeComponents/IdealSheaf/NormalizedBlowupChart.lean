import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.Normalization.FiniteNormalizationGenerators
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open scoped BigOperators
namespace Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart.IntegralClosurePow
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mono {A B : Subalgebra k K} (h : A ≤ B) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn A b) : Desingularization.LogRegularModels.IsUnitIn B b :=
  ⟨h hb.1, hb.2.1, h hb.2.2⟩

theorem localization_adjoin_of_localization {A₀ A : Subalgebra k K} (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c) (X : Set K) :
    ∀ x ∈ Algebra.adjoin k ((A : Set K) ∪ X), ∃ c ∈ Algebra.adjoin k ((A₀ : Set K) ∪ X), ∃ b ∈ Algebra.adjoin k ((A₀ : Set K) ∪ X),
      Desingularization.LogRegularModels.IsUnitIn (Algebra.adjoin k ((A : Set K) ∪ X)) b ∧ x * b = c := by
  set A1 := Algebra.adjoin k ((A : Set K) ∪ X)
  set B1 := Algebra.adjoin k ((A₀ : Set K) ∪ X)
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₀B : A₀ ≤ B1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hone : Desingularization.LogRegularModels.IsUnitIn A1 (1 : K) := ⟨A1.one_mem, one_ne_zero, by rw [inv_one]; exact A1.one_mem⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨c, hc, b, hb, hu, e⟩ := hloc x hx
      exact ⟨c, hA₀B hc, b, hA₀B hb, isUnitIn_mono hAA1 hu, e⟩
    · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, B1.one_mem, hone, mul_one x⟩
  | algebraMap r => exact ⟨algebraMap k K r, B1.algebraMap_mem r, 1, B1.one_mem, hone, mul_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
    obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
    refine ⟨c1 * b2 + c2 * b1, B1.add_mem (B1.mul_mem hc1 hb2) (B1.mul_mem hc2 hb1), b1 * b2, B1.mul_mem hb1 hb2,
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
    rw [← h1, ← h2]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
    obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
    refine ⟨c1 * c2, B1.mul_mem hc1 hc2, b1 * b2, B1.mul_mem hb1 hb2, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
    rw [← h1, ← h2]; ring

theorem normalizedBlowupChart_le_adjoin_integralClosureIdeal [Desingularization.PerfectBaseField k] {A₀ A : Subalgebra k K} (hle : A₀ ≤ A) (hFG : A₀.FG)
    (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c) (hFr : SpansFractionField A) {S : Set K}
    (hS : S.Finite) {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) :
    ∃ e, ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  set A1 := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / a) '' S) with hA1
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfg : (Algebra.adjoin k ((A₀ : Set K) ∪ (fun f => f / a) '' S)).FG := fg_adjoin_union_of_finite hFG (hS.image _)
  have hle1 : Algebra.adjoin k ((A₀ : Set K) ∪ (fun f => f / a) '' S) ≤ A1 :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ hle)
  have hfr : SpansFractionField A1 := fun x => by
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hFr x
    exact ⟨p, hAA1 hp, q, hAA1 hq, hq0, rfl⟩
  obtain ⟨T, hT, hTe⟩ := Desingularization.SemistableReduction.SemistableCharts.NormalizationFiniteness.exists_finite_spanIn_eq_normalization_of_fg (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) hle1 hfg hfr (localization_adjoin_of_localization hloc _)
  have hz : ∀ z ∈ T, ∃ e, ∀ d ≥ e, z * a ^ d ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun z hzT => exists_mul_pow_mem_integralClosureIdeal ha ha0 (isIntegral_of_mem_normalization hB (by
      rw [← SetLike.mem_coe, hTe]; exact Submodule.subset_span hzT))
  choose! e he using hz
  refine ⟨max 1 (hT.toFinset.sup e), fun d hd => ?_⟩
  set B := Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) with hBdef
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hicl : ∀ x ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), x / a ^ d ∈ B :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hspan : ∀ x ∈ (Submodule.span A S ^ d : Submodule A K),
      x ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun x hx => hI.span.2.2.1 (Submodule.subset_span hx)
  have hA1B : A1 ≤ B := Algebra.adjoin_le (by
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hAB hx
    · have h := Submodule.mul_mem_mul (Submodule.subset_span hs : s ∈ Submodule.span A S)
        (pow_mem_span_pow (A := A) ha (d - 1))
      rw [← pow_succ', show d - 1 + 1 = d by omega] at h
      have := hicl _ (hspan _ h)
      have e2 : s / a = s * a ^ (d - 1) / a ^ d := by
        rw [show a ^ d = a * a ^ (d - 1) by rw [← pow_succ']; congr 1; omega]
        field_simp
      show s / a ∈ B
      rw [e2]; exact this)
  have hGeneratorsMem : ∀ z ∈ T, z ∈ B := fun z hzT => by
    have h := hicl _ (he z hzT d (le_trans (Finset.le_sup (hT.mem_toFinset.mpr hzT))
      (le_trans (le_max_right _ _) hd)))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)] at h
  intro x hx
  have hx' : x ∈ Desingularization.LogRegularModels.spanIn A1 T := by rw [← hTe]; exact hx
  unfold Desingularization.LogRegularModels.spanIn at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact hGeneratorsMem z hz
  | zero => exact B.zero_mem
  | add _ _ _ _ h h' => exact B.add_mem h h'
  | smul c x _ h => exact B.mul_mem (hA1B c.2) h

end Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart.IntegralClosurePow

namespace Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem normalizedBlowupChart_eq_adjoin_integralClosureIdeal {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] (A₀ A : Subalgebra k K) (S : Set K)
    (hle : A₀ ≤ A) (hFG : A₀.FG) (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c) (hFr : SpansFractionField A) (hS : S.Finite) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := by
  have key : ∀ a, ∃ e, a ∈ S → a ≠ 0 → ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := fun a => by
    by_cases h : a ∈ S ∧ a ≠ 0
    · obtain ⟨e, he⟩ := IntegralClosurePow.normalizedBlowupChart_le_adjoin_integralClosureIdeal hle hFG hloc hFr hS h.1 h.2
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using key
  refine ⟨hS.toFinset.sup e, fun d hd a ha ha0 => le_antisymm
    (he a ha ha0 d (le_trans (Finset.le_sup (hS.mem_toFinset.mpr ha)) hd))
    (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.adjoin_div_pow_le_normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k) ha0 d)⟩

end Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart
