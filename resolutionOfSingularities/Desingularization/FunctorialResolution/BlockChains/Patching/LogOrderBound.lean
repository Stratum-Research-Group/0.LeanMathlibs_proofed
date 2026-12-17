import Desingularization.SemistableReduction.Patching.LogOrderBound
import Desingularization.FunctorialResolution.BlockChains.Patching.TaylorCoeffSpanStabilization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_isUnitIn_taylorCoeffSpanStabilizesFrom_on_away (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) {A R : Subalgebra k K} (hAc : Desingularization.LogRegularModels.IsAffineChart A) (hAW : Desingularization.LogRegularModels.spec A ⊆ Desingularization.LogRegularModels.normalizedBlowup F.X s) (hRA : R ∈ Desingularization.LogRegularModels.spec A)
    (hg : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) : ∃ t ∈ A, Desingularization.LogRegularModels.IsUnitIn R t ∧ ∃ n, ∀ R' ∈ Desingularization.LogRegularModels.spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n := by
  have hW : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨Sπ, hSπf, hSπA, -, hπS⟩ := (L.model.var hW).2.2.2.1.1 A hAc hAW
  obtain ⟨C⟩ := hg
  obtain ⟨t, htA, htu, a₀, hLC⟩ := L.goodChart K (Desingularization.LogRegularModels.pullback F.X F.π) A R hAc hRA ⟨Sπ, hSπf, hSπA, hπS⟩ C
  have ht0 : t ≠ 0 := htu.2.1
  have hA1 := L.base.away_chart hAc htA ht0
  have hA1W : Desingularization.LogRegularModels.spec (away A t) ⊆ Desingularization.LogRegularModels.normalizedBlowup F.X s := by
    rw [hA1.2]
    exact fun R' h => hAW h.1
  have hWv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X s) := (L.model.var hW).1
  obtain ⟨SJ, -, hSJA, -, hSJ⟩ :=
    (L.model.pullbackIdealQuasiCoherent K j F (Desingularization.LogRegularModels.normalizedBlowup F.X s) (Desingularization.LogRegularModels.normalizedBlowup F.X s) J hW (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.isOpenSubspace_self hWv) hJ).1 (away A t) hA1.1 hA1W
  obtain ⟨n, hn⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_taylorCoeffSpanStabilizesFrom_of_isEtaleLogChart L FC F hLC hSJA hSJ
  exact ⟨t, htA, htu, n, hn⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_taylorCoeffSpanStabilizesFrom_on_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) : ∃ ν, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → TaylorCoeffSpanStabilizesFrom F J R ν := by
  have hW : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨⟨sC, hsfin, -, hsc, hWeq⟩, -⟩ := (L.model.var hW).1
  have hAW : ∀ A ∈ sC, Desingularization.LogRegularModels.spec A ⊆ Desingularization.LogRegularModels.normalizedBlowup F.X s := fun A hA R hR => by
    rw [hWeq]
    exact Set.mem_biUnion hA hR
  have key : ∀ A ∈ sC, ∃ N : ℕ, ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → TaylorCoeffSpanStabilizesFrom F J R N := by
    intro A hA
    set T : Set K := {t | t ∈ A ∧ t ≠ 0 ∧ ∃ n : ℕ, ∀ R' ∈ Desingularization.LogRegularModels.spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n} with hTdef
    obtain ⟨T', hT'T, hT'fin, hcov⟩ := L.base.qc (T := T) (hsc A hA) (fun t ht => ht.1)
    have hex : ∀ t ∈ T', ∃ n : ℕ, ∀ R' ∈ Desingularization.LogRegularModels.spec (away A t), TaylorCoeffSpanStabilizesFrom F J R' n := fun t ht => (hT'T ht).2.2
    choose! nf hnf using hex
    obtain ⟨N, hN⟩ := (hT'fin.image nf).bddAbove
    refine ⟨N, fun R hRA hg => ?_⟩
    obtain ⟨t, htA, htu, n, hn⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_isUnitIn_taylorCoeffSpanStabilizesFrom_on_away L FC F hs hJ (hsc A hA) (hAW A hA) hRA hg
    obtain ⟨t', ht'T', ht'u⟩ := hcov R hRA ⟨t, ⟨htA, htu.2.1, n, hn⟩, htu⟩
    have ht'T := hT'T ht'T'
    have hRt : R ∈ Desingularization.LogRegularModels.spec (away A t') := by
      rw [(L.base.away_chart (hsc A hA) ht'T.1 ht'T.2.1).2]
      exact ⟨hRA, ht'u⟩
    exact taylorCoeffSpanStabilizesFrom_mono (hnf t' ht'T' R hRt) (hN ⟨t', ht'T', rfl⟩)
  choose! NA hNA using key
  obtain ⟨M, hM⟩ := (hsfin.image NA).bddAbove
  refine ⟨M, fun R hRW hg => ?_⟩
  have hRW' := hRW
  rw [hWeq] at hRW'
  simp only [Set.mem_iUnion] at hRW'
  obtain ⟨A, hA, hRA⟩ := hRW'
  exact taylorCoeffSpanStabilizesFrom_mono (hNA A hA R hRA hg) (hM ⟨A, hA, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.logOrderBoundedOnGoodLocus_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : LogOrderBoundedOnGoodLocus k := by
  intro K _ _ j F s J hs hJ
  obtain ⟨ν, hν⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_taylorCoeffSpanStabilizesFrom_on_normalizedBlowup L FC F hs hJ
  refine ⟨ν, fun w hw ⟨R, hR, hg⟩ => ?_⟩
  obtain ⟨c, τ, h0, hT, hst⟩ := hν R hR.1 hg
  obtain ⟨-, hpt, -, hJR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.isModelCenter_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hk := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.hasCoeffsIn_taylor_of_isLogTranslation L.taylorPt hpt c τ h0 hT
  have htay := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.taylorMapComputesDerivNormAndBallSup_of_localAlgebraInputs L FC K j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨hDle, f1, hf1, d1, hd1, hDeq⟩ := htay.1 ν
  obtain ⟨hBle, f2, hf2, d2, hBeq⟩ := htay.2 1 zero_le_one le_rfl
  apply le_antisymm
  · rw [← hDeq]
    have := hBle f1 hf1 d1
    rwa [one_pow, mul_one] at this
  · rw [← hBeq, one_pow, mul_one]
    have hx : coeff d2 (τ f2) ∈ Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.pullback F.X J R) ν) :=
      hst d2.degree (Submodule.subset_span ⟨f2, hf2, d2, le_rfl, rfl⟩)
    have hD0 : 0 ≤ maxDerivNorm F s J ν w := by
      rw [← hDeq]
      exact w.nonneg _
    have := mul_le_of_mem_spanIn w hR.2 (taylorCoeffsDegreeLE_subset (⇑τ) hk hJR ν) zero_le_one hD0
      (fun t ⟨f, hf, d, hd, ht⟩ => by rw [mul_one, ht]; exact hDle f hf d hd) _ hx
    rwa [mul_one] at this

end TaylorCoeffSpan

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.logOrderBoundedOnGoodLocus_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : LogOrderBoundedOnGoodLocus k := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.logOrderBoundedOnGoodLocus_of_familyResults L FC

end Desingularization.SemistableReduction.Cubes
