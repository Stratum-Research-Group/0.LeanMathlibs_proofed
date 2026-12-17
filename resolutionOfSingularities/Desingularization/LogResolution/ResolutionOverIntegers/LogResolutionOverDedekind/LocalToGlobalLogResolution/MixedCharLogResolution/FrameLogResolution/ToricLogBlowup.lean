import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogResolutionExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricLogRegular
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

export Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity (IsSncWithDivisorsPrincipal IsLogRegularWithDivisorsPrincipal)

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def SncPrincipalLocusIsOpen : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0)
    {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), IsAdmissibleFrame p true F → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
    ∀ W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → IsOpenSubspace V W →
      IsOpenSubspace {R ∈ V | Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R} V

def SncOfSncForSubdivisorLogBlowup : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0)
    {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), IsAdmissibleFrame p true F → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
    ∀ W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R) →
      ∀ (S : Finset (Fin m)) (V₁ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) V V₁ →
        ∀ R₁ ∈ V₁, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R₁ → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R₁

def IntegrallyClosedMonomialOfPrincipalOnLogBlowup : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0)
    {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), IsAdmissibleFrame p true F → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
    ∀ W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R) →
      ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → (∀ R ∈ V, idealIntegralClosure R (J R) = J R) →
      ∀ V₁ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V₁ → (∀ R₁ ∈ V₁, IsPrincipalAt (pullback V J) R₁) →
        ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D J R

def LogBlowupCompOnSnc : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0)
    {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), IsAdmissibleFrame p true F → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
    ∀ W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R) →
      ∀ V₁ V₂ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V₁ → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V₁ V₂ →
        Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V₂

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
