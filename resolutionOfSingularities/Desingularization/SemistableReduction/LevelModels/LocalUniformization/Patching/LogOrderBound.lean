import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorCoeffSpanStabilization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_taylorCoeffSpanStabilizesFrom_away (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) {A R : Subalgebra vk.integer K} (hAc : GlobalPrincipalization.IsAffineChart A) (hAW : spec A ⊆ normalizedBlowup F.X s) (hRA : R ∈ spec A)
    (hg : HasLogCoordinates (pullback F.X F.π) R) : ∃ t ∈ A, IsUnitIn R t ∧ ∃ n, ∀ R' ∈ spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n := by
  have hW : F.IsAdmissibleBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨Sπ, hSπf, hSπA, -, hπS⟩ := (L.model.var hW).2.2.2.1.1 A hAc hAW
  obtain ⟨C⟩ := hg
  obtain ⟨t, htA, htu, a₀, hLC⟩ := L.goodChart K (pullback F.X F.π) A R hAc hRA ⟨Sπ, hSπf, hSπA, hπS⟩ C
  have ht0 : t ≠ 0 := htu.2.1
  have hA1 := L.base.away_chart hAc htA ht0
  have hA1W : spec (away A t) ⊆ normalizedBlowup F.X s := by
    rw [hA1.2]; exact fun R' h => hAW h.1
  have hWv : IsSeparatedVariety (normalizedBlowup F.X s) := (L.model.var hW).1
  obtain ⟨SJ, hSJf, hSJA, -, hSJ⟩ :=
    (L.model.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X s) (normalizedBlowup F.X s) J hW (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hWv) hJ).1 (away A t) hA1.1 hA1W
  obtain ⟨n, hn⟩ := exists_taylorCoeffSpanStabilizesFrom_of_isLogChart L FC F ⟨A, hAc, hRA⟩ C hLC hSJf hSJA hSJ
  exact ⟨t, htA, htu, n, hn⟩

theorem exists_taylorCoeffSpanStabilizesFrom_of_hasLogCoordinates (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) : ∃ ν, ∀ R ∈ normalizedBlowup F.X s, HasLogCoordinates (pullback F.X F.π) R → TaylorCoeffSpanStabilizesFrom F J R ν := by
  have hW : F.IsAdmissibleBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨⟨sC, hsfin, -, hsc, hWeq⟩, -⟩ := (L.model.var hW).1
  have hAW : ∀ A ∈ sC, spec A ⊆ normalizedBlowup F.X s := fun A hA R hR => by
    rw [hWeq]; exact Set.mem_biUnion hA hR
  have key : ∀ A ∈ sC, ∃ N : ℕ, ∀ R ∈ spec A, HasLogCoordinates (pullback F.X F.π) R → TaylorCoeffSpanStabilizesFrom F J R N := by
    intro A hA
    set T : Set K := {t | t ∈ A ∧ t ≠ 0 ∧ ∃ n : ℕ, ∀ R' ∈ spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n} with hTdef
    obtain ⟨T', hT'T, hT'fin, hcov⟩ := L.base.qc (T := T) (hsc A hA) (fun t ht => ht.1)
    have hex : ∀ t ∈ T', ∃ n : ℕ, ∀ R' ∈ spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n := fun t ht => (hT'T ht).2.2
    choose! nf hnf using hex
    obtain ⟨N, hN⟩ := (hT'fin.image nf).bddAbove
    refine ⟨N, fun R hRA hg => ?_⟩
    obtain ⟨t, htA, htu, n, hn⟩ := exists_isUnitIn_taylorCoeffSpanStabilizesFrom_away L FC F hs hJ (hsc A hA) (hAW A hA) hRA hg
    obtain ⟨t', ht'T', ht'u⟩ := hcov R hRA ⟨t, ⟨htA, htu.2.1, n, hn⟩, htu⟩
    have ht'T := hT'T ht'T'
    have hRt : R ∈ spec (away A t') := by
      rw [(L.base.away_chart (hsc A hA) ht'T.1 ht'T.2.1).2]; exact ⟨hRA, ht'u⟩
    exact taylorCoeffSpanStabilizesFrom_mono (hnf t' ht'T' R hRt) (hN ⟨t', ht'T', rfl⟩)
  choose! NA hNA using key
  obtain ⟨M, hM⟩ := (hsfin.image NA).bddAbove
  refine ⟨M, fun R hRW hg => ?_⟩
  have hRW' := hRW
  rw [hWeq] at hRW'
  simp only [Set.mem_iUnion] at hRW'
  obtain ⟨A, hA, hRA⟩ := hRW'
  exact taylorCoeffSpanStabilizesFrom_mono (hNA A hA R hRA hg) (hM ⟨A, hA, rfl⟩)

theorem logOrderBoundedOnGoodLocus_of_taylorCoeffSpan (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : LogOrderBoundedOnGoodLocus vk := by
  intro K _ _ j F s J hs hJ
  obtain ⟨ν, hν⟩ := exists_taylorCoeffSpanStabilizesFrom_of_hasLogCoordinates L FC F hs hJ
  refine ⟨ν, fun w hw ⟨R, hR, hg⟩ => ?_⟩
  obtain ⟨c, τ, h0, hT, hst⟩ := hν R hR.1 hg
  obtain ⟨-, hpt, -, hJR⟩ := isCenterOnModel_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeffs_mem_of_isLogTranslation L.taylorPt hpt c τ h0 hT
  have htay := taylorMapComputesNorms_of_familyLemmas L FC K j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨hDle, f1, hf1, d1, hd1, hDeq⟩ := htay.1 ν
  obtain ⟨hBle, f2, hf2, d2, hBeq⟩ := htay.2 1 zero_le_one le_rfl
  apply le_antisymm
  · rw [← hDeq]
    have := hBle f1 hf1 d1
    rwa [one_pow, mul_one] at this
  · rw [← hBeq, one_pow, mul_one]
    have hx : coeff d2 (τ f2) ∈ span R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) ν) :=
      hst d2.degree (Submodule.subset_span ⟨f2, hf2, d2, le_rfl, rfl⟩)
    have hD0 : 0 ≤ maxTaylorCoeffNorm F s J ν w := by rw [← hDeq]; exact w.nonneg _
    have := toFun_mul_le_of_mem_span w hR.2 (taylorCoeffsOfDegreeLE_subset (⇑τ) hk hJR ν) zero_le_one hD0
      (fun t ⟨f, hf, d, hd, ht⟩ => by rw [mul_one, ht]; exact hDle f hf d hd) _ hx
    rwa [mul_one] at this

end TaylorCoeffSpan

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem logOrderBoundedOnGoodLocus_of_familyLemmas (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : LogOrderBoundedOnGoodLocus vk := TaylorCoeffSpan.logOrderBoundedOnGoodLocus_of_taylorCoeffSpan L FC

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
