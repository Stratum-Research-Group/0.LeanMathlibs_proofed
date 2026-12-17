import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartIndependenceOfJacobianIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormOneFromBallCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem jacobianIdealWithNormExists_of_generatorWithNormExists (hM : ModelProperties Λ) (h2 : JacobianNormIndependentOfCharts (Vp := Vp) (t := t) F)
    (h3 : JacobianIdealGeneratorWithNormExists (Vp := Vp) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) F) :
    JacobianIdealWithNormExists (Vp := Vp) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) F := by
  intro hB hAC V W hV hW hWV
  obtain ⟨Jc, hJc, hgen⟩ := h3 hB V W hV hW hWV
  refine ⟨Jc, hJc, ?_⟩
  intro P hP c c' h L D j' τ' hA hσ hD hj
  obtain ⟨⟨hPX, hP1, ⟨R', hR'W, hc⟩, hlt⟩, -⟩ := id hP
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, -, -⟩ := id hW
  have h1' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.one_not_mem_pullback_of_isCenter F hM hW0m P hlt (hWW0.1 hR'W) hc
  have hFp : F.p = p := by
    have h1 : (F.p : Λ) ∈ RingHom.ker red := by
      rw [hB.red_ker]; exact (IsLocalRing.mem_maximalIdeal _).2 F.p_nonunit
    have h2 : (F.p : κ) = 0 := by simpa using (RingHom.mem_ker.1 h1)
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) F.p_prime).1
      ((CharP.cast_eq_zero_iff κ p F.p).1 h2)).symm
  obtain ⟨c₂, c₂', hn₂, L₂, D₂, hR'c₂, hA₂, hσ₂, hD₂, a, hnorm, hJR⟩ := hgen hFp R' hR'W h1'
  obtain ⟨j₂, τ₂, hl₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.ChartLiftsOfBoundaryPoints.exists_isChartLift_of_mem_boundaryPoints Vp F Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hM hW P hP
    R' hR'W hc c₂' hR'c₂
  rw [h2 hAC V W hV hW hWV P hP c c' h L D j' τ' c₂ c₂' hn₂ L₂ D₂ j₂ τ₂ hA hσ hD hj hA₂ hσ₂ hD₂ hl₂]
  have haR : ((a : c₂'.A) : K) ∈ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'c₂ a.2
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.ChartLiftsOfBoundaryPoints.untiltIdealNorm_eq_of_eq_spanIn_singleton Vp W Jc P R' _ hR'W hc
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.ChartLiftsOfBoundaryPoints.isCenter_unique Vp F hM hW0m hWW0 P hPX hP1 R' hR'W hc) haR hJR]
  exact (hnorm P hP hc j₂ τ₂ hl₂).symm
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem jacobianConditionOfPrincipalBoundary_of_jacobianIdeal (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (h2 : JacobianChartIndependentOfBaseGermOfPrincipal Λ p κ red s t φ) (h4 : JacobianIdealOfChartIndependenceAtAllTowerLevels Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianConditionOfPrincipalBoundary Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK hPB i
  haveI hFi : FaithfulSMul Λ (T.Kf i) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ K (T.Kf i)]
    exact (algebraMap K (T.Kf i)).injective.comp (FaithfulSMul.algebraMap_injective Λ K)
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)
  let F₀ : InvertibleBoundaryVariety Λ K 0 p t := { toEquivariantBoundaryVariety := B.F, pe := hOK.1, algebraMap_mem_boundaryIdeal := hOK.2.1, pinv := hPB }
  have hsc : BoundaryContainsParameters (T.X' i).F t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.boundaryContainsParameters_of_frameOverBase hBase F₀ (T.X' i)
  have hpinv : ∀ R ∈ (T.X' i).F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt (T.X' i).F.π R :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase hPB (T.X' i)
  have hI := h2 hB K O V B T hG hGood hOK hPB i hFi
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.jacobianIsInvertibleMonomialIdeal_of_logCoordinatesMonomial V (T.X' i).F hB hZ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hRk
    ((T.X' i).pEq.trans hOK.1) hsc hpinv
    (logCoordinatesMonomialUnderDomination_of_frobeniusLiftBase (T.X' i).F hB hM)
    (jacobianIdealWithNormExists_of_generatorWithNormExists V (T.X' i).F hM hI (h4 hB K O V B T hG hGood hOK hPB i hFi hGood.1 hGood.2.1
      hGood.2.2.1 hGood.2.2.2.1 (hGood.2.2.2.2 i (T.Kf i) (T.X' i)) hsc hpinv hI))

theorem jacobianConditionOfPrincipalBoundary_of_ballCoordinates (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (h5 : FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) (T : CubeTower B.F), BaseGermAxioms V t B T →
      IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallCoordinatesExistWithDistinguishedRelation V t (T.X' i).F) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianConditionOfPrincipalBoundary Λ p κ red s t φ :=
  jacobianConditionOfPrincipalBoundary_of_jacobianIdeal Λ p κ red s t φ hZ hRk
    (CommonChartRefinement.jacobianChartIndependentOfBaseGermOfPrincipal_of_refinement Λ p κ red s t φ
      (CommonChartRefinement.commonChartRefinementOfBaseGermOfPrincipal_of_chartExists Λ p κ red s t φ hZ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hRk
        (logCoordinatesMonomialAtAllTowerLevels Λ p κ red s t φ))
      (jacobianNormEqOneOfBaseGerm_of_ballCoordinates Λ p κ red s t φ hRk h5))
    (jacobianIdealOfChartIndependenceAtAllTowerLevels_of_monomial Λ p κ red s t φ hZ hRk (jacobianNormMonomialNearPointAtAllTowerLevels_of_ballCoords Λ p κ red s t φ hRk h5))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
