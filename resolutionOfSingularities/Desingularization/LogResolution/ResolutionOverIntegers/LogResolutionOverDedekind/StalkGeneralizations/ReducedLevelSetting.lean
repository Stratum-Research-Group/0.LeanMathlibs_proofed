import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ComponentSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.FiberSaturatedLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.RelativeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.LevelSetExtension

noncomputable def expLevel (r n : ℕ) : ℝ := Real.exp (-((n : ℝ) / r))

structure ReducedLevelSetting (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CohenRingData.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing p))] (m : ℕ) where
  K : Type u
  [instField : Field K]
  [instAlgebraField : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K]
  [faith : FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K]
  F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K 0
  okF : IsStandardFrame p true F
  D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K)
  dd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D
  sat : IsFiberSaturated F D
  a : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  qa : F.IsAdmissibleIdeal F.X a
  qb : F.IsAdmissibleIdeal F.X b
  l : ℕ
  I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  hI : IdealsCosupportedInBoundary F I
  prX : ∀ R ∈ F.X, IsPrincipalAt a R ∧ IsPrincipalAt b R ∧ IsPrincipalAt F.π R ∧ ∀ i, IsPrincipalAt (I i) R
  r : ℕ
  n₀ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
  n' : ℕ
  hr : 0 < r
  hn : n₀ < n₁ ∧ n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n'
  Ws : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K
  str : IsSncNeighborhood F D (sublevelSet F a b (expLevel r n₀)) Ws Vs
  prVs : ∀ R ∈ Vs, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R

attribute [instance] ReducedLevelSetting.instField ReducedLevelSetting.instAlgebraField ReducedLevelSetting.faith

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.LevelSetExtension
