import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.SubstitutionCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

section
variable (L : CommutativeAlgebraHypotheses k)
include L

theorem pullback_subset_spanIn_of_dominates {j} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J)
    {R S : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) (lS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR : Dominates S R) :
    pullback F.X J R ⊆ R ∧ (∀ f ∈ pullback F.X J R, f ∈ pullback F.X J S) ∧ pullback F.X J S ⊆ spanIn S (pullback F.X J R) := by
  have hX := F.var
  have ptR := isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : pullback F.X J R = spanIn R (J R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : pullback F.X J S = spanIn S (J R0) := L.idls.pull_at hX hR0 lS (dominates_trans hSR dRR0)
  have h0 : J R0 ⊆ R0 := (L.idls.at_pt (isOpenIn_space L F) hJ hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact spanIn_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ subset_spanIn R _ hy) hx

theorem isLogRegular_and_seeEachOther_of_isLogBlowupPoint (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) (D : LogOrderNumericalProperties k) (hCn : CenterAndPrincipalityProperties k) {j} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K}
    {w : SeminormPoint k K} {R S : Subalgebra k K} (hPi : BoundaryIdealPrincipal F) (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (cR : IsCenterOnBlowup F s w R) (cS : IsCenterOnBlowup F s' w S) (hg : IsLogRegular (pullback F.X F.π) R)
    (hLogBlowupPoint : IsLogBlowupPoint (pullback F.X F.π) R S) :
    IsLogRegular (pullback F.X F.π) S ∧ SeeEachOther F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := isPoint_of_mem_normalizedBlowup L F.var hs.1 cR.1
  have ptS := isPoint_of_mem_normalizedBlowup L F.var hs'.1 cS.1
  have lS := (hB.pt ptS).1
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := hLogBlowupPoint
  obtain ⟨hπR, hπRS, hπSR⟩ := pullback_boundaryIdeal_subset_spanIn_of_dominates L hs cR.1 lS dSR
  obtain ⟨D0, hDf, hD⟩ := exists_finite_exponents_adjoin_eq C.e (monomials (pullback F.X F.π) R)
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
    obtain ⟨hJR, hJRS, hJSR⟩ := pullback_subset_spanIn_of_dominates L hs hJ.1 cR.1 lS dSR
    have hJS : pullback F.X J S ⊆ S := fun x hx => mem_of_mem_span_of_subset (fun y hy => dSR.1 (hJR hy)) x (hJSR hx)
    have hJRS' : pullback F.X J R ⊆ S := fun x hx => dSR.1 (hJR hx)
    have TR := T K j F s J hs hJ w hw R cR C τR hcR hTR
    have TS := T K j F s' J hs' hJ w hw S cS C' τS hcS hTS
    refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
    · obtain ⟨upR, f0, hf0, d0, hd0, eR⟩ := TR.1 n
      obtain ⟨upS, f1, hf1, d1, hd1, eS⟩ := TS.1 n
      apply le_antisymm
      · rw [← eS]
        have := toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s J n w by rw [← eR]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upR g hg e he)
          f1 (hJSR hf1) d1 hd1
        simpa using this
      · rw [← eR]
        have := toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s' J n w by rw [← eS]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upS g hg e he)
          f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 hd0
        simpa using this
    · obtain ⟨upR, f0, hf0, d0, eR⟩ := TR.2 r hr0 hr1
      obtain ⟨upS, f1, hf1, d1, eS⟩ := TS.2 r hr0 hr1
      apply le_antisymm
      · rw [← eS]
        exact toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' (Finsupp.degree d1) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s J r w by rw [← eR]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upR g hg e)) f1 (hJSR hf1) d1 le_rfl
      · rw [← eR]
        exact toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS (Finsupp.degree d0) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s' J r w by rw [← eS]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upS g hg e)) f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 le_rfl
  refine ⟨⟨C'⟩, ?_, key⟩
  have prR : IsPrincipalAt (pullback F.X s) R := (L.normalizedBlowup.var F.var hs.1).2.2.1 R cR.1
  have prS' : IsPrincipalAt (pullback F.X s') S := (L.normalizedBlowup.var F.var hs'.1).2.2.1 S cS.1
  have prS : IsPrincipalAt (pullback F.X s) S := hCn.pr_up hs hs' cR.1 cS.1 dSR prR
  have gdS : IsLogRegularAtCenter F s' w := ⟨S, cS, ⟨C'⟩⟩
  have gdR : IsLogRegularAtCenter F s w := ⟨R, cR, ⟨C⟩⟩
  have p1 : ModelControlsIdealAt F s' s w := hCn.pr_see hPi hs' hs hw gdS ⟨S, cS, prS⟩
  have p2 : ModelControlsIdealAt F s' s' w := hCn.pr_see hPi hs' hs' hw gdS ⟨S, cS, prS'⟩
  have b2 := ((D K j F s' s' hs' hs' w hw).1.1 p2).2
  have e := (key s' hs').2 1 zero_le_one le_rfl
  have p3 : ModelControlsIdealAt F s s' w := (D K j F s s' hs hs' w hw).1.2 ⟨gdR, e ▸ b2⟩
  exact ⟨p3, p1⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logBlowupProperties_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) : LogBlowupProperties k where
  refl := fun hR => isLogBlowupPoint_refl L hR
  trans := fun _ hs hR hg h1 h2 => isLogBlowupPoint_trans L hs hR hg h1 h2
  good := fun hPi hs hs' hw cR cS hg hLogBlowupPoint => isLogRegular_and_seeEachOther_of_isLogBlowupPoint L FC T D Cn hPi hs hs' hw cR cS hg hLogBlowupPoint
  mono := fun hs hs' hw cR cS hSR hT hicl => isLogBlowupPoint_of_integralClosureIdeal_eq_monomial L hs hs' hw cR cS hSR hT hicl
  base := fun hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy => isLogBlowupPoint_of_isLogBlowupPoint_of_dominates L hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
