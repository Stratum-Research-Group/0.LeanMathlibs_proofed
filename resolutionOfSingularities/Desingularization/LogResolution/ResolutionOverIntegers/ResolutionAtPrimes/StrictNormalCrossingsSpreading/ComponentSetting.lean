import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ComponentFrame
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

structure ComponentSetting (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra (intLocalizationAtPrime.{u} p) K] where
  F : EquivariantBoundaryVariety (intLocalizationAtPrime.{u} p) K 0
  okF : IsAdmissibleFrame p true F
  m : ℕ
  D : Fin (m + 1) → Set (Subalgebra (intLocalizationAtPrime.{u} p) K)
  dd : IsDivisorData F D
  sat : IsResidueCharUnitOnDivisors F D
  Wa : PointSpace (intLocalizationAtPrime.{u} p) K
  model : F.IsBlowupModel Wa
  O : Subalgebra (intLocalizationAtPrime.{u} p) K
  hO : O ∈ D 0
  KH : Type u
  [instFieldComponentField : Field KH]
  [instAlgebraComponentField : Algebra (intLocalizationAtPrime.{u} p) KH]
  ρ : O →ₐ[intLocalizationAtPrime.{u} p] KH
  res : IsResidueMap O ρ
  FH : EquivariantBoundaryVariety (intLocalizationAtPrime.{u} p) KH 0
  hfr : IsComponentFrame F Wa O ρ FH

attribute [instance] ComponentSetting.instFieldComponentField ComponentSetting.instAlgebraComponentField

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
