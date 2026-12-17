import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GermAxiomRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogRegularCubeMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialVisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GoodBallPointGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms (eq_of_log_div_eq)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms (idealNorm_pos_of_isAdmissibleIdeal)
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem germTrans_of_transitive (htr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SeenMonomiallyTransOfContainsParameters k tb) : MonomialAtTrans k p κ red sb tb φ := by
  intro hD K _ _ _ O _ _ _ V B T _ hB i s t J hJ w hts hsJ
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  have := faithfulSMul_field T i
  exact htr (T.Kf i) i (T.X' i).F (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase HasBoundaryVarietyAxioms.base hB.2.1 (T.X' i)) (isPrincipalAt_boundaryIdeal T i) s.1 t.1 J
    (isAdmissibleIdeal_of_isStableOn _ s.2) (isAdmissibleIdeal_of_isStableOn _ t.2) (isAdmissibleIdeal_of_isStableOn _ hJ) w.1 w.2 hts hsJ

theorem germMulDown_of_goodBallPoint (hG : ExistsPointRealizingMonomialBound k tb) : MonomialAtLeftFactorOfMonomialAtMul k p κ red sb tb φ := by
  intro hD K _ _ _ O _ _ _ V B T _ hB i s a b ha hb w h
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  have := faithfulSMul_field T i
  exact PrincipalBoundaryGermAxioms.isSeenMonomiallyAt_left_of_idealMul hG (T.X' i).F (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase HasBoundaryVarietyAxioms.base hB.2.1 (T.X' i)) (isPrincipalAt_boundaryIdeal T i)
    (isAdmissibleIdeal_of_isStableOn _ s.2) (isAdmissibleIdeal_of_isStableOn _ ha) (isAdmissibleIdeal_of_isStableOn _ hb) w.2 h

theorem germLocal_of_goodBallPoint (hG : ExistsPointRealizingMonomialBound k tb) : MonomialAtOfLogRatioLevelSet k p κ red sb tb φ := by
  intro hD K _ _ _ O _ _ _ V B T _ hB i s a b J J' w hsa hsb hlev hsJ
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  have := faithfulSMul_field T i
  have hM : ModelProperties k := HasBoundaryVarietyAxioms.model
  obtain ⟨w', hw'L, hb⟩ := PrincipalBoundaryGermAxioms.exists_normSphere_isSeenMonomiallyAt_iff_idealNorm_le hG (T.X' i).F (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase HasBoundaryVarietyAxioms.base hB.2.1 (T.X' i)) (isPrincipalAt_boundaryIdeal T i)
    (isAdmissibleIdeal_of_isStableOn _ s.2) w.2 hsa
  let u : CubeNormSphere T i := ⟨w', hw'L⟩
  have eqn : ∀ c : StableRationalIdeal V tb B T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 c.J w.1 →
      idealNorm (T.X' i).F.X c.J w' = idealNorm (T.X' i).F.X c.J w.1 := fun c h =>
    le_antisymm ((hb c.J (isAdmissibleIdeal_of_isStableOn _ c.hJ)).1.1 h) (hb c.J (isAdmissibleIdeal_of_isStableOn _ c.hJ)).2
  have hlu : logNorm J u = logNorm J' u := by
    refine hlev u ?_
    unfold logNorm
    rw [show u.1 = w' from rfl, eqn a hsa, eqn b hsb]
  have hlw : logNorm J w = logNorm J' w := hlev w rfl
  have hJu : logNorm J u = logNorm J w := by
    unfold logNorm; rw [show u.1 = w' from rfl, eqn J hsJ]
  have h' : logNorm J' u = logNorm J' w := by rw [← hlu, hJu, hlw]
  have heq : idealNorm (T.X' i).F.X J'.J w' = idealNorm (T.X' i).F.X J'.J w.1 :=
    eq_of_log_div_eq (idealNorm_pos_of_isAdmissibleIdeal hM _ (isAdmissibleIdeal_of_isStableOn _ J'.hJ) hw'L) (idealNorm_pos_of_isAdmissibleIdeal hM _ (isAdmissibleIdeal_of_isStableOn _ J'.hJ) w.2) J'.hD h'
  exact (hb J'.J (isAdmissibleIdeal_of_isStableOn _ J'.hJ)).1.2 heq.le

theorem germAxioms_of_goodBallPoint (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularOfCube k tb) (htr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SeenMonomiallyTransOfContainsParameters k tb) (hG : ExistsPointRealizingMonomialBound k tb) :
    BaseGermConditions k p κ red sb tb φ :=
  GermAxiomClauses.germAxioms_of_up_trans_mulDown_loc k p κ red sb tb φ (PullToExtensionMonomial.monomialAtPullToExtension_of_logRegularOfCube k p κ red sb tb φ hC) (germTrans_of_transitive k p κ red sb tb φ htr) (germMulDown_of_goodBallPoint k p κ red sb tb φ hG)
    (germLocal_of_goodBallPoint k p κ red sb tb φ hG)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GoodBallPointGermAxioms
