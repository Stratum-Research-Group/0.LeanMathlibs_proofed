import Desingularization.SemistableReduction.Patching.LogBlowupPointLaws
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.Patching.LogBlowupPointTransitivity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.LogBlowupPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k)
include L

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.pullback_subset_spanIn_of_isCoherentIdeal {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J)
    {R S : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (lS : BirationalAlgebra.IsLocalSubalgebra S) (hSR : Desingularization.LogRegularModels.Dominates S R) :
    Desingularization.LogRegularModels.pullback F.X J R ⊆ R ∧ (∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, f ∈ Desingularization.LogRegularModels.pullback F.X J S) ∧ Desingularization.LogRegularModels.pullback F.X J S ⊆ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X J R) := by
  have hX := F.var
  have ptR := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : Desingularization.LogRegularModels.pullback F.X J R = Desingularization.LogRegularModels.spanIn R (J R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : Desingularization.LogRegularModels.pullback F.X J S = Desingularization.LogRegularModels.spanIn S (J R0) := L.idls.pull_at hX hR0 lS (dominates_trans hSR dRR0)
  have h0 : J R0 ⊆ R0 := (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isOpenSubspace_self L F) hJ hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact spanIn_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ subset_spanIn R _ hy) hx

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogRegular_and_boundsMutually_of_isLogBlowupPoint (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (T : TaylorMapComputesDerivNormAndBallSup k) (D : TaylorNormNumericalProperties k) (hCn : CenterPrincipalityOpennessProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' : Desingularization.LogRegularModels.IdealSheaf k K}
    {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hPi : IsPrincipalUniformizer F) (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (cR : IsCenterOnNormalizedBlowup F s w R) (cS : IsCenterOnNormalizedBlowup F s' w S) (hg : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (hLogBlowupPoint : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S) :
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ BoundsMutually F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L F.var hs.1 cR.1
  have ptS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L F.var hs'.1 cS.1
  have lS := (hB.pt ptS).1
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := hLogBlowupPoint
  obtain ⟨hπR, hπRS, hπSR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.pullback_boundaryIdeal_subset_spanIn L hs cR.1 lS dSR
  obtain ⟨D0, hDf, hD⟩ := exists_finite_adjoin_laurentMonomial_eq C.e (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (fun m hm => let ⟨a, _, h⟩ := L.monoForm K _ R ptR C m hm; ⟨a, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨-, C', φ, -, -, hT⟩ :=
    exists_logCoordinates_of_mem_spec_normalization_adjoin hB L.goodChart L.chartGood L.chartSat ptR hπR hπRS hπSR C D0 hDf hSE
  obtain ⟨τR, hcR, hTR, hRR⟩ := (L.taylorPt K _ R ptR C).1 1
  obtain ⟨τS, hcS, hTS, hSS⟩ := (L.taylorPt K _ S ptS C').1 1
  have hτS : ∀ f ∈ S, HasCoeffsIn (S : Set K) (τS f) := hSS (one_mem _)
  obtain ⟨cc, hcc, hRS⟩ := hT τR τS ⟨hcR, hTR.1, hTR.2.1, hTR.2.2⟩ ⟨hcS, hTS.1, hTS.2.1, hTS.2.2⟩
  obtain ⟨-, -, hinv⟩ := L.reparam K S w cS.2 cc 0 hcc.1 (fun d => by rw [map_zero]; exact zero_mem _)
  obtain ⟨cc', hcc', hcc'e⟩ := hinv hcc
  have hSR' : ∀ f ∈ S, τS f = subst cc' (τR f) := fun f hf => by rw [hRS f, hcc'e _ (hτS f hf)]
  have hτRS : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τR r) := by
    intro r hr d
    rw [hRS r]
    have h := FC.seriesExpansion_exists.coefIn_subst (R := S) (S := {1}) hcc.1 (fun e => mem_spanIn_one_iff.2 (hτS r hr e)) d
    exact mem_spanIn_one_iff.1 h
  have key : ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w := by
    intro J hJ
    obtain ⟨hJR, hJRS, hJSR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.pullback_subset_spanIn_of_isCoherentIdeal L hs hJ.1 cR.1 lS dSR
    have hJS : Desingularization.LogRegularModels.pullback F.X J S ⊆ S := fun x hx => mem_of_mem_span_of_subset (fun y hy => dSR.1 (hJR hy)) x (hJSR hx)
    have hJRS' : Desingularization.LogRegularModels.pullback F.X J R ⊆ S := fun x hx => dSR.1 (hJR hx)
    have TR := T K j F s J hs hJ w hw R cR C τR hcR hTR
    have TS := T K j F s' J hs' hJ w hw S cS C' τS hcS hTS
    refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
    · obtain ⟨upR, f0, hf0, d0, hd0, eR⟩ := TR.1 n
      obtain ⟨upS, f1, hf1, d1, hd1, eS⟩ := TS.1 n
      apply le_antisymm
      · rw [← eS]
        have := weighted_coeff_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s J n w by rw [← eR]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upR g hg e he)
          f1 (hJSR hf1) d1 hd1
        simpa using this
      · rw [← eR]
        have := weighted_coeff_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s' J n w by rw [← eS]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upS g hg e he)
          f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 hd0
        simpa using this
    · obtain ⟨upR, f0, hf0, d0, eR⟩ := TR.2 r hr0 hr1
      obtain ⟨upS, f1, hf1, d1, eS⟩ := TS.2 r hr0 hr1
      apply le_antisymm
      · rw [← eS]
        exact weighted_coeff_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' (Finsupp.degree d1) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s J r w by rw [← eR]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upR g hg e)) f1 (hJSR hf1) d1 le_rfl
      · rw [← eR]
        exact weighted_coeff_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS (Finsupp.degree d0) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s' J r w by rw [← eS]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upS g hg e)) f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 le_rfl
  refine ⟨⟨C'⟩, ?_, key⟩
  have prR : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R := (L.normalizedBlowupChartDescription.var F.var hs.1).2.2.1 R cR.1
  have prS' : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s') S := (L.normalizedBlowupChartDescription.var F.var hs'.1).2.2.1 S cS.1
  have prS : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) S := hCn.pr_up hs hs' cR.1 cS.1 dSR prR
  have gdS : IsLogRegularAtCenterOnBlowup F s' w := ⟨S, cS, ⟨C'⟩⟩
  have gdR : IsLogRegularAtCenterOnBlowup F s w := ⟨R, cR, ⟨C⟩⟩
  have p1 : ModelBoundsTaylorNorm F s' s w := hCn.pr_see hPi hs' hs hw gdS ⟨S, cS, prS⟩
  have p2 : ModelBoundsTaylorNorm F s' s' w := hCn.pr_see hPi hs' hs' hw gdS ⟨S, cS, prS'⟩
  have b2 := ((D K j F s' s' hs' hs' w hw).1.1 p2).2
  have e := (key s' hs').2 1 zero_le_one le_rfl
  have p3 : ModelBoundsTaylorNorm F s s' w := (D K j F s s' hs hs' w hw).1.2 ⟨gdR, e ▸ b2⟩
  exact ⟨p3, p1⟩

end
end Desingularization.SemistableReduction.Cubes.LogBlowupPoint

namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.Cubes.LogBlowupPoint
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.localLogBlowupProperties_of_taylorNormNumericalProperties (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (T : TaylorMapComputesDerivNormAndBallSup k) (D : TaylorNormNumericalProperties k) (Cn : CenterPrincipalityOpennessProperties k) : LocalLogBlowupProperties k where
  refl := fun hR => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_refl L hR
  trans := fun _ hs hR hg h1 h2 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_trans L hs hR hg h1 h2
  good := fun hPi hs hs' hw cR cS hg hLogBlowupPoint => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogRegular_and_boundsMutually_of_isLogBlowupPoint L FC T D Cn hPi hs hs' hw cR cS hg hLogBlowupPoint
  mono := fun hs hs' hw cR cS hSR hT hicl => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_of_integralClosureIdeal_eq_monomials L hs hs' hw cR cS hSR hT hicl
  base := fun hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_of_dominates L hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy

end Desingularization.SemistableReduction.Cubes
