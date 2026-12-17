import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SublevelSet
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {m : ℕ}

theorem isSncWithDivisorsPrincipal_sncOpen (c : LevelExtensionData.{u} p m) : ∀ R ∈ c.Vs, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R := by
  intro R hR
  by_cases h1 : (1 : c.K) ∈ pullback c.F.X c.F.π R
  · exact isSncWithDivisors_of_off_boundary p c.K c.F c.D c.okF c.dd c.Ws c.str.1 R (c.str.2.1.1 hR) h1
  · exact ⟨c.str.2.2.1 R hR h1, c.str.2.2.2.1 R hR⟩

theorem isAdmissibleIdeal_and_isMonomialAt_levelIdeal (c : LevelExtensionData.{u} p m) (n : ℕ) :
    c.F.IsAdmissibleIdeal c.Vs (pullback c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r n)) ∧
    ∀ R ∈ c.Vs, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback c.F.X c.F.π) c.D (pullback c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r n)) R := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hXv : IsNormalVariety c.F.X := c.F.var
  have hXm : c.F.IsBlowupModel c.F.X := (hM.self c.F).1
  have hQπ : c.F.IsAdmissibleIdeal c.F.X c.F.π := (hM.self c.F).2
  have hXX : IsOpenSubspace c.F.X c.F.X := ComponentHypersurface.isOpenSubspace_self hXv
  have hWs := c.str.1
  have hVsWs := c.str.2.1
  have hWsv : IsNormalVariety c.Ws := (hM.var hWs).1
  have hOv : LiesOver c.Ws c.F.X := (hM.var hWs).2.2.1.1
  have hVsVs : IsOpenSubspace c.Vs c.Vs := ComponentHypersurface.isOpenSubspace_self_of_isOpenSubspace hVsWs
  have qA : c.F.IsAdmissibleIdeal c.F.X (idealPow c.a c.r) := (hM.qops hXm hXX c.qa c.qa).2.2.1 c.r
  have qBr : c.F.IsAdmissibleIdeal c.F.X (idealPow c.b c.r) := (hM.qops hXm hXX c.qb c.qb).2.2.1 c.r
  have qPn : c.F.IsAdmissibleIdeal c.F.X (idealPow c.F.π n) := (hM.qops hXm hXX hQπ hQπ).2.2.1 n
  have qBP : c.F.IsAdmissibleIdeal c.F.X (idealMul (idealPow c.b c.r) (idealPow c.F.π n)) := (hM.qops hXm hXX qBr qPn).1
  have qL : c.F.IsAdmissibleIdeal c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r n) := (hM.qops hXm hXX qA qBP).2.1
  have pQ := fun {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} (hJ : c.F.IsAdmissibleIdeal c.F.X J) =>
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p c.K 0 c.F c.Ws c.Vs J hWs hVsWs hJ
  refine ⟨pQ qL, fun R hR => ?_⟩
  obtain ⟨R0, hR0, hd⟩ := hOv R (hVsWs.1 hR)
  have hloc : IsLocalSubalgebra R := PrincipalityTransfer.isLocalSubalgebra_of_mem_of_isNormalVariety hB hWsv (hVsWs.1 hR)
  have hex : ∃ R1 ∈ c.F.X, Dominates R R1 := ⟨R0, hR0, hd⟩
  have oL := hI.pull_ops (W := c.F.X) (I := idealPow c.a c.r) (J := idealMul (idealPow c.b c.r) (idealPow c.F.π n)) hXv hloc hex
  have oA := hI.pull_ops (W := c.F.X) (I := c.a) (J := c.a) hXv hloc hex
  have oB := hI.pull_ops (W := c.F.X) (I := c.b) (J := c.b) hXv hloc hex
  have oP := hI.pull_ops (W := c.F.X) (I := c.F.π) (J := c.F.π) hXv hloc hex
  have oBP := hI.pull_ops (W := c.F.X) (I := idealPow c.b c.r) (J := idealPow c.F.π n) hXv hloc hex
  have pA : IsPrincipalAt (pullback c.F.X (idealPow c.a c.r)) R :=
    PrincipalityTransfer.isPrincipalAt_congr (oA.2.2 c.r).symm (PrincipalityTransfer.isPrincipalAt_idealPow (c.prVs R hR).1 c.r)
  have pBP : IsPrincipalAt (pullback c.F.X (idealMul (idealPow c.b c.r) (idealPow c.F.π n))) R :=
    PrincipalityTransfer.isPrincipalAt_congr oBP.1.symm (PrincipalityTransfer.isPrincipalAt_idealMul
      (PrincipalityTransfer.isPrincipalAt_congr (oB.2.2 c.r).symm (PrincipalityTransfer.isPrincipalAt_idealPow (c.prVs R hR).2 c.r))
      (PrincipalityTransfer.isPrincipalAt_congr (oP.2.2 n).symm (PrincipalityTransfer.isPrincipalAt_idealPow (c.str.2.2.2.1 R hR) n)))
  have mA := isMonomialIdealAt_of_isPrincipalAt hI hVsVs (pQ qA).1 hR pA
    ((boundaryIdealWithDivisors_subset_pullback c.F.X c.F.π c.D R).trans ((pQ qA).2.2 R hR))
  have mBP := isMonomialIdealAt_of_isPrincipalAt hI hVsVs (pQ qBP).1 hR pBP
    ((boundaryIdealWithDivisors_subset_pullback c.F.X c.F.π c.D R).trans ((pQ qBP).2.2 R hR))
  have hadd := isMonomialIdealAt_idealAdd mA mBP
  first
    | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at *
    | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at *
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal
  rw [oL.2.1]
  exact hadd

theorem exists_isLogBlowup_isPrincipalAt_levelIdeal (hTR : ToricResolutionMonomialIdeal.{u} p) (hSDC : GoodSetOfSncOpenInModel.{u} p) (c : LevelExtensionData.{u} p m) :
    ∃ Vs0 : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback c.F.X c.F.π) c.D c.Vs Vs0 ∧
      ∀ R ∈ Vs0, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R ∧ IsPrincipalAt (pullback c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r c.n₂)) R := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hWs := c.str.1
  have hVsWs := c.str.2.1
  rcases c.Vs.eq_empty_or_nonempty with hE | hne
  · have hQ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p c.K 0 c.F c.Ws c.Vs c.F.π hWs hVsWs (hM.self c.F).2
    refine ⟨normalizedBlowup c.Vs (pullback c.F.X c.F.π), ⟨pullback c.F.X c.F.π, hQ.1, fun R hR => ?_, hQ.2.2, rfl⟩, ?_⟩
    · rw [hE] at hR; exact hR.elim
    · rintro R ⟨R0, hR0, -⟩
      rw [hE] at hR0; exact hR0.elim
  · have hG := hSDC c.K c.F c.D c.okF c.dd c.Ws c.Vs hWs hVsWs hne (isSncWithDivisorsPrincipal_sncOpen c)
    obtain ⟨hLq, hLm⟩ := isAdmissibleIdeal_and_isMonomialAt_levelIdeal c c.n₂
    obtain ⟨m', hm'i, hm'm, hm'c, hm's, -⟩ := hTR c.K c.F c.D c.Ws c.Vs hWs hVsWs hG
      (pullback c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r c.n₂)) hLq.1 hLm hLq.2.2
    refine ⟨normalizedBlowup c.Vs m', ⟨m', hm'i, hm'm, hm'c, rfl⟩, fun R' hR' => ⟨(hm's R' hR').1, ?_⟩⟩
    have hloc := ComponentHypersurface.isLocalSubalgebra_of_mem_normalizedBlowup hR'
    have hP := (hm's R' hR').2
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact PrincipalityTransfer.isPrincipalAt_congr
      (hI.pull_pull c.F.var hG.2.2.1 hG.2.2.2.1 hloc ⟨R, hR, hd⟩) hP

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization
