import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ComponentResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution

structure ComponentSetting (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CohenRingData.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing p))] (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K] where
  F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K 0
  okF : IsStandardFrame p true F
  m : ℕ
  D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K)
  dd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D
  sat : ResidueCharUnitOnDivisors F D
  Wa : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  model : F.IsBlowupModel Wa
  O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  hO : O ∈ D 0
  KH : Type u
  [instFieldResidueField : Field KH]
  [instAlgebraResidueField : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) KH]
  ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p] KH
  res : IsResidueMap O ρ
  FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) KH 0
  hfr : IsComponentFrame F Wa O ρ FH

attribute [instance] ComponentSetting.instFieldResidueField ComponentSetting.instAlgebraResidueField

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution
