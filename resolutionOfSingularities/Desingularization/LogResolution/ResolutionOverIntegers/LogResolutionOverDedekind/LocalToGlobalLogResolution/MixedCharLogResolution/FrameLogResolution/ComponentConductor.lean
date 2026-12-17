import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def NormalizedBlowupEqLogBlowupNearLevel : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]
    (aH bH : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH), h.FH.IsAdmissibleIdeal h.FH.X aH → h.FH.IsAdmissibleIdeal h.FH.X bH →
  ∀ (r n : ℕ), 0 < r →
  ∀ (VH VH1 V0 : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (j0 : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH), h.FH.IsAdmissibleIdeal h.FH.X j0 →
    IsOpenSubspace VH h.FH.X →
    (∀ S ∈ VH, IsPrincipalAt (pullback h.FH.X (idealAdd (idealPow aH r) (idealMul (idealPow bH r) (idealPow h.FH.π n)))) S) →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) VH VH1 →
    (∃ W1, h.FH.IsBlowupModel W1 ∧ IsOpenSubspace VH1 W1) →
    IsOpenSubspace V0 (normalizedBlowup h.FH.X j0) → IsOpenSubspace V0 VH1 →
    IsTubeNeighborhood h.FH V0 (sublevelSet h.FH aH bH (Real.exp (-((n : ℝ) / r)))) →
    (∀ S ∈ VH1, (1 : h.KH) ∈ pullback h.FH.X h.FH.π S → S ∈ V0) →
    ∀ S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH, (∃ T ∈ levelOpen h.FH VH aH bH r n, Dominates S T) →
      (S ∈ normalizedBlowup h.FH.X j0 ↔ S ∈ VH1)

def BlowupBoundaryConductorIdealEq : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH),
    h.FH.IsAdmissibleIdeal h.FH.X j0 → IsCoherentIdeal h.FH.X MM → blowup h.FH.X MM = normalizedBlowup h.FH.X j0 →
    (∀ S ∈ normalizedBlowup h.FH.X j0, IsPrincipalAt (pullback h.closure conductor) S ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) S) →
    blowup h.closure (h.blowupCenterIdeal MM) = normalizedBlowup h.FH.X j0

def IdealCosupportEqBoundaryCosupport : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH),
    IsCoherentIdeal h.FH.X MM → IsCosupportedIn h.FH.X MM h.FH.π →
    IsCosupportedIn h.closure (h.blowupCenterIdeal MM) h.boundaryIdealOnClosure ∧ IsCosupportedIn h.closure h.boundaryIdealOnClosure (h.blowupCenterIdeal MM)

def IdealMonomialOnSncOpenOfLogBlowup : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (NH NH1 : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH), ((p : ℕ) : h.KH) ≠ 0 →
    h.FH.IsAdmissibleIdeal h.FH.X j0 → blowup h.FH.X MM = normalizedBlowup h.FH.X j0 → (∀ S ∈ h.FH.X, idealIntegralClosure S (MM S) = MM S) →
    IsCoherentIdeal h.FH.X MM → IsCosupportedIn h.FH.X MM h.FH.π →
    IsOpenSubspace NH h.FH.X → (∀ S ∈ NH, (1 : h.KH) ∉ pullback h.FH.X h.FH.π S →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) S) → (∀ S ∈ NH, IsPrincipalAt (pullback h.FH.X h.FH.π) S) →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) NH NH1 →
    (∀ S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH, (∃ T ∈ NH, Dominates S T) → (S ∈ normalizedBlowup h.FH.X j0 ↔ S ∈ NH1)) →
    ∀ S ∈ NH, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) (h.blowupCenterIdeal MM) S

def IdealMonomialOnSncOpenOfPrincipal : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (NH : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH),
    h.FH.IsAdmissibleIdeal h.FH.X j0 → blowup h.FH.X MM = normalizedBlowup h.FH.X j0 → (∀ S ∈ h.FH.X, idealIntegralClosure S (MM S) = MM S) →
    IsCoherentIdeal h.FH.X MM → IsCosupportedIn h.FH.X MM h.FH.π →
    IsOpenSubspace NH h.FH.X → (∀ S ∈ NH, (1 : h.KH) ∉ pullback h.FH.X h.FH.π S →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) S) → (∀ S ∈ NH, IsPrincipalAt (pullback h.FH.X h.FH.π) S) →
    (∀ S ∈ NH, IsPrincipalAt j0 S) →
    ∀ S ∈ NH, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) (h.blowupCenterIdeal MM) S

def ComponentChartResidueImage : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (S : Set K) (f g : K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ h.Wa → R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A → R ≤ h.O →
    (∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, h.OffOtherComponents R') →
    (∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R' = spanIn R' {f}) → S.Finite → S ⊆ A → g ∈ S →
    (∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R' = spanIn R' (insert f S)) →
    ∀ hgO : g ∈ h.O, h.ρ ⟨g, hgO⟩ ≠ 0 →
      adjoinFractions A S g ≤ h.O ∧
      (∀ r ∈ adjoinFractions A S g, ∀ hr : r ∈ h.O, (h.ρ ⟨r, hr⟩ = 0 ↔ r ∈ saturationKernel A (adjoinFractions A S g) f g)) ∧
      ∀ T ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (residueSubalgebra h.O h.ρ (adjoinFractions A S g)), T ∈ blowup h.closure (h.blowupCenterIdeal MM)

def SncOnNormalizedBlowupOfTraceSnc : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    (∀ R ∈ h.Wa, (1 : K) ∉ pullback h.F.X h.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) (fun i => h.D i.succ) R) →
    (∀ R ∈ h.Wa, IsPrincipalAt (pullback h.F.X h.F.π) R) →
    (∀ R ∈ h.Wa, ∀ O' ∈ h.D 0, O' ≠ h.O → ¬ (R ≤ h.O ∧ R ≤ O')) →
    h.FH.IsAdmissibleIdeal h.FH.X j0 →
    (∀ S ∈ normalizedBlowup h.FH.X j0, (1 : h.KH) ∉ pullback h.FH.X h.FH.π S →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) S) →
    (∀ S ∈ normalizedBlowup h.FH.X j0, IsPrincipalAt (pullback h.closure conductor) S ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) S) →
    blowup h.closure (h.blowupCenterIdeal MM) = normalizedBlowup h.FH.X j0 →
    IsCosupportedIn h.closure (h.blowupCenterIdeal MM) h.boundaryIdealOnClosure → IsCosupportedIn h.closure h.boundaryIdealOnClosure (h.blowupCenterIdeal MM) →
    IsCoherentIdeal h.Wa JJ → (∀ R ∈ h.Wa, h.OffOtherComponents R → JJ R = componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R) →
    ∃ e₀ : ℕ, ∀ e, e₀ ≤ e → ∀ R' ∈ normalizedBlowup h.Wa (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)), R' ≤ h.O →
      (1 : K) ∉ pullback h.F.X h.F.π R' → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R'

def MonomialComponentIdealOfMonomialTrace : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (N : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (e : ℕ),
    IsOpenSubspace N h.Wa → (∀ R ∈ N, (1 : K) ∉ pullback h.F.X h.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R) →
    (∀ R ∈ N, IsPrincipalAt (pullback h.F.X h.F.π) R) →
    (∀ R ∈ h.Wa, h.OffOtherComponents R → JJ R = componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R) →
    (∀ S ∈ componentPart h.O h.ρ N, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) (h.blowupCenterIdeal MM) S) →
    IsCosupportedIn h.closure (h.blowupCenterIdeal MM) h.boundaryIdealOnClosure → IsCosupportedIn h.closure h.boundaryIdealOnClosure (h.blowupCenterIdeal MM) →
    ∀ R ∈ N, h.OffOtherComponents R →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback h.F.X h.F.π) h.D (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)) R ∧
      pullback h.F.X h.F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R)

def ConductorAdmissible : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH],
    h.FH.IsAdmissibleIdeal h.FH.X (pullback h.closure conductor) ∧
    ∀ S ∈ h.FH.X, (∃ T ∈ h.closure, Dominates S T ∧ IsRegularLocalRing T) → (1 : h.KH) ∈ pullback h.closure conductor S

def ExistsPointOverResidue : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0), IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH), IsResidueMap O ρ →
  ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
  ∀ w' ∈ FH.normSphere, ∃ w ∈ F.normSphere, PointOverResidue O ρ w w' ∧
    (∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X J →
      idealNorm F.X J w = idealNorm FH.X (pullbackAlong W O ρ (pullback F.X J)) w') ∧
    ∀ R ∈ W, R ≤ O → ∀ S ∈ FH.X, Dominates S (residueSubalgebra O ρ R) → w'.IsCentredAt S → w.IsCentredAt R

def ComponentRestrictionSnc : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0), IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH), IsResidueMap O ρ →
  ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
  ∀ V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsOpenSubspace V W →
    (∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) → (∀ R ∈ V, IsPrincipalAt (pullback F.X F.π) R) →
    IsOpenSubspace (componentPart O ρ V) FH.X ∧
    (∀ S ∈ componentPart O ρ V, (1 : KH) ∉ pullback FH.X FH.π S → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback FH.X FH.π) (traceDivisors F D O ρ) S) ∧
    (∀ S ∈ componentPart O ρ V, IsPrincipalAt (pullback FH.X FH.π) S) ∧
    ∀ C : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsTubeNeighborhood F V C →
      IsTubeNeighborhood FH (componentPart O ρ V) {w' | w' ∈ FH.normSphere ∧ ∃ w ∈ C, PointOverResidue O ρ w w'}

def NormSublevelSetSubsetTube : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0), IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ Wa Wb V' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel Wa → F.IsBlowupModel Wb → (∀ R' ∈ Wb, ∃ R ∈ Wa, Dominates R' R) →
    IsOpenSubspace V' Wb →
    (∀ R' ∈ Wb, (1 : K) ∉ pullback F.X F.π R' → (∃ O ∈ D 0, R' ≤ O) → R' ∈ V') →
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      {w | w ∈ F.normSphere ∧ idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (D 0)) w ≤ Real.exp (1 - (ν : ℝ))} ⊆ F.tube V'

def ExistsLogBlowupPrincipalizingMonomialIdeals : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0), IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ (Wa N Wb Vb : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (c₁ c₂ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    F.IsBlowupModel Wa → IsOpenSubspace N Wa → (∀ R ∈ N, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) →
    (∀ R ∈ N, IsPrincipalAt (pullback F.X F.π) R) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D N {R' ∈ Wb | ∃ T ∈ N, Dominates R' T} →
    F.IsBlowupModel Wb → IsOpenSubspace Vb Wb → (∀ R ∈ Vb, IsPrincipalAt (pullback F.X F.π) R) →
    (∀ R ∈ Vb, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R ∨ ∃ T ∈ N, Dominates R T) →
    IsCoherentIdeal Vb c₁ → IsCoherentIdeal Vb c₂ → (∀ R ∈ Vb, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D c₁ R ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D c₂ R) →
    IsCosupportedIn Vb c₁ (pullback F.X F.π) → IsCosupportedIn Vb c₂ (pullback F.X F.π) →
    ∃ V'' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D Vb V'' ∧
      (∀ R ∈ V'', (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) ∧
      (∀ R ∈ V'', IsPrincipalAt (pullback F.X F.π) R ∧ IsPrincipalAt (pullback Vb c₁) R ∧ IsPrincipalAt (pullback Vb c₂) R) ∧
      ∃ W'' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W'' ∧ IsOpenSubspace V'' W''

def ExistsPointCentredOnComponent : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (flat : Bool), IsAdmissibleFrame p flat F →
  ∀ {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R →
  ∀ i, ∀ O ∈ D i, R ≤ O → ∃ w ∈ F.normSphere, w.IsCentredAt R ∧ w.R = O

def NormalizedBlowupEqBlowupIntegralClosurePow : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (H : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsNormalVariety H → IsQuasiProjective H →
  ∀ j₀ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsCoherentIdeal H j₀ →
    ∃ d : ℕ, 0 < d ∧ blowup H (fun R => idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K))) =
      normalizedBlowup H j₀

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
