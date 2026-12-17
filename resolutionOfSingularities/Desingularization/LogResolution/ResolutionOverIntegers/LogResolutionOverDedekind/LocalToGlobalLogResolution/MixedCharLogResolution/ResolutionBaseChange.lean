import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.TopologyRestrictScalars
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

theorem resolutionStatementBaseChange_of_realizableBaseChange (hReal : RealizableBaseChange.{u}) (m : ℕ) : ResolutionStatementBaseChange.{u} m := by
  intro hS p _ K _ _ F hOK hp D hD hSat a b ha hb q q' hq hqq Ws Vs hStr hab l I hI hIV
  obtain ⟨d⟩ := nonempty_finiteBaseChangeDatum_of_natCast_ne_zero p K hp
  let _ := d.baseAlgebra
  let _ := d.fieldAlgebra
  have := d.isScalarTower
  have := d.faithfulSMul
  have : Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (PowerSeriesBaseRing.{u} d.b)) := ⟨Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.toricAdicChart_properties _⟩
  have h := d.isFiniteLocalBaseChange
  obtain ⟨F'', hX, hπ, hOK''⟩ := isAdmissibleFrame_baseChange p d F hOK
  have hF : IsFrameRestrictScalars F F'' := isFrameRestrictScalars_of_eq hX hπ
  have ra := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := PowerSeriesBaseRing.{u} d.b) a
  have rb := isIdealSheafRestrictScalars_idealSheafBaseChange (Λ'' := PowerSeriesBaseRing.{u} d.b) b
  have rI : ∀ i, IsIdealSheafRestrictScalars (I i) (idealSheafBaseChange (Λ'' := PowerSeriesBaseRing.{u} d.b) (I i)) := fun i => isIdealSheafRestrictScalars_idealSheafBaseChange _
  have hab'' : ∀ R ∈ spaceRestrictScalars (Λ'' := PowerSeriesBaseRing.{u} d.b) Vs,
      IsPrincipalAt (pullback F''.X (idealSheafBaseChange a)) R ∧ IsPrincipalAt (pullback F''.X (idealSheafBaseChange b)) R := by
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨(isPrincipalAt_iff (hF.pullback ra) R).1 (hab R hR).1,
      (isPrincipalAt_iff (hF.pullback rb) R).1 (hab R hR).2⟩
  have hIV'' : ∀ i, ∀ R ∈ spaceRestrictScalars (Λ'' := PowerSeriesBaseRing.{u} d.b) Vs,
      IsPrincipalAt (pullback F''.X (idealSheafBaseChange (I i))) R := by
    rintro i _ ⟨R, hR, rfl⟩
    exact (isPrincipalAt_iff (hF.pullback (rI i)) R).1 (hIV i R hR)
  obtain ⟨J'', hJ1, hJ2⟩ := hS d.b K F'' hOK'' (divisorsRestrictScalars D) ((isDivisorData_iff hF D).1 hD)
    (hReal _ _ K h F F'' hSat hX hπ)
    (idealSheafBaseChange a) (idealSheafBaseChange b) ((isAdmissibleIdeal_space_iff h hF ra).1 ha) ((isAdmissibleIdeal_space_iff h hF rb).1 hb) q q' hq hqq
    (spaceRestrictScalars Ws) (spaceRestrictScalars Vs)
    ((isSncStructureNear_sublevelSet_iff h hF D ra rb _ Ws Vs).1 hStr) hab'' l (fun i => idealSheafBaseChange (I i))
    ((idealsCosupportedInBoundary_iff h hF rI).1 hI) hIV''
  have rJ := isIdealSheafRestrictScalars_idealSheafDescent (Λ := PowerSeriesBaseRing.{u} p) J''
  exact ⟨idealSheafDescent J'', (isLogResolutionIdealPrincipalBoundary_iff h hF D rI rJ).2 hJ1,
    (extendsSncStructureNear_sublevelSet_iff h hF D ra rb rJ _ Vs).2 hJ2⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
