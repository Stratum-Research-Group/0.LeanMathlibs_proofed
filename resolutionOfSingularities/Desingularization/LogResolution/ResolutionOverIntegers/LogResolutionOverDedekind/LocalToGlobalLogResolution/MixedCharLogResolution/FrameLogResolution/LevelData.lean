import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def levelIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (a b : IdealSheaf k K) (r n : ℕ) : IdealSheaf k K :=
  idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))
end

noncomputable def level (r n : ℕ) : ℝ := Real.exp (-((n : ℝ) / r))

structure LevelExtensionData (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (m : ℕ) where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  [faith : FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0
  okF : IsAdmissibleFrame p true F
  D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
  dd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D
  sat : IsFiberSaturated F D
  a : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  qa : F.IsAdmissibleIdeal F.X a
  qb : F.IsAdmissibleIdeal F.X b
  l : ℕ
  I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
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
  Ws : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  str : IsSncStructureNear F D (sublevelSet F a b (level r n₀)) Ws Vs
  prVs : ∀ R ∈ Vs, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R

attribute [instance] LevelExtensionData.instField LevelExtensionData.instAlgebra LevelExtensionData.faith

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {m : ℕ}

def ExistsExtendingBlowup (c : LevelExtensionData.{u} p m) : Prop :=
  ∃ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, IsLogResolutionIdealPrincipalBoundary c.F c.D c.I J ∧ ExtendsSncStructureNear c.F c.D (normalizedBlowup c.F.X J) c.Vs (sublevelSet c.F c.a c.b (level c.r c.n'))

def LevelLogBlowupData (c : LevelExtensionData.{u} p m) (Vs0 Vs1 V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback c.F.X c.F.π) c.D c.Vs Vs0 ∧ (∃ W0, c.F.IsBlowupModel W0 ∧ IsOpenSubspace Vs0 W0) ∧
  (∀ R ∈ Vs0, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R ∧ IsPrincipalAt (pullback c.F.X (levelIdeal c.F c.a c.b c.r c.n₂)) R) ∧
  IsLogResolutionIdealPrincipalBoundary c.F (fun i => c.D i.succ) c.I Ja ∧
  (∀ R ∈ normalizedBlowup c.F.X Ja, ∀ O ∈ c.D 0, ∀ O' ∈ c.D 0, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O')) ∧
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback c.F.X c.F.π) (fun i => c.D i.succ) Vs0 Vs1 ∧
  IsOpenSubspace V0a Vs1 ∧ IsOpenSubspace V0a (normalizedBlowup c.F.X Ja) ∧
  (∀ R ∈ V0a, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R ∧ IsPrincipalAt (pullback c.F.X (levelIdeal c.F c.a c.b c.r c.n₂)) R) ∧
  IsTubeNeighborhood c.F V0a (sublevelSet c.F c.a c.b (level c.r c.n₁)) ∧
  IsTubeNeighborhood c.F (levelOpen c.F V0a c.a c.b c.r c.n₂) (sublevelSet c.F c.a c.b (level c.r c.n₃))

def ComponentIdealData (c : LevelExtensionData.{u} p m) (V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K)
    (O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) {KH : Type u} [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH)
    (FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) : Prop :=
  IsResidueMap O ρ ∧ IsComponentFrame c.F (normalizedBlowup c.F.X Ja) O ρ FH ∧ IsAdmissibleFrame p true FH ∧
  FH.IsAdmissibleIdeal FH.X j0 ∧ IsCoherentIdeal FH.X MM ∧
  (∀ S ∈ normalizedBlowup FH.X j0, (1 : KH) ∉ pullback FH.X FH.π S → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback FH.X FH.π) (traceDivisors c.F c.D O ρ) S) ∧
  (∀ S ∈ normalizedBlowup FH.X j0, IsPrincipalAt (pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) S ∧ IsPrincipalAt (pullback FH.X FH.π) S) ∧
  blowup (componentClosure (normalizedBlowup c.F.X Ja) O ρ) (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) = normalizedBlowup FH.X j0 ∧
  IsCosupportedIn (componentClosure (normalizedBlowup c.F.X Ja) O ρ) (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM)
    (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) ∧
  IsCosupportedIn (componentClosure (normalizedBlowup c.F.X Ja) O ρ) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π))
    (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) ∧
  ∀ S ∈ componentPart O ρ (levelOpen c.F V0a c.a c.b c.r c.n₂),
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback FH.X FH.π) (traceDivisors c.F c.D O ρ)
      (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) S

def ComponentSncBlowupData (c : LevelExtensionData.{u} p m) (V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K)
    (Wb Vb : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) : Prop :=
  c.F.IsBlowupModel Wb ∧ (∀ R' ∈ Wb, ∃ R ∈ normalizedBlowup c.F.X Ja, Dominates R' R) ∧ IsOpenSubspace Vb Wb ∧
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback c.F.X c.F.π) c.D (levelOpen c.F V0a c.a c.b c.r c.n₂)
    {R' ∈ Wb | ∃ T ∈ levelOpen c.F V0a c.a c.b c.r c.n₂, Dominates R' T} ∧
  {R' ∈ Wb | ∃ T ∈ levelOpen c.F V0a c.a c.b c.r c.n₂, Dominates R' T} ⊆ Vb ∧
  (∀ R' ∈ Wb, (1 : c.K) ∉ pullback c.F.X c.F.π R' → (∃ O ∈ c.D 0, R' ≤ O) → R' ∈ Vb) ∧
  (∀ R ∈ Vb, IsPrincipalAt (pullback c.F.X c.F.π) R) ∧
  ∀ R ∈ Vb, (1 : c.K) ∉ pullback c.F.X c.F.π R →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback c.F.X c.F.π) c.D R ∨ ∃ T ∈ levelOpen c.F V0a c.a c.b c.r c.n₂, Dominates R T

def QuotientLevelData (c : LevelExtensionData.{u} p m) (Vb : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (a' b' : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K)
    (W'' V'' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (s : ℚ) : Prop :=
  c.F.IsAdmissibleIdeal c.F.X a' ∧ c.F.IsAdmissibleIdeal c.F.X b' ∧ 0 < s ∧
  IsSncStructureNear c.F c.D (sublevelSet c.F a' b' (Real.exp (-((0 : ℚ) : ℝ)))) W'' V'' ∧
  (∀ R ∈ V'', IsPrincipalAt (pullback c.F.X a') R ∧ IsPrincipalAt (pullback c.F.X b') R) ∧
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback c.F.X c.F.π) c.D Vb V'' ∧
  sublevelSet c.F c.a c.b (level c.r c.n') ⊆ sublevelSet c.F a' b' (Real.exp (-(s : ℝ))) ∧
  (∀ w ∈ c.F.normSphere, (∃ O ∈ c.D 0, w.R = O) → w ∈ sublevelSet c.F a' b' (Real.exp (-(s : ℝ))))

variable (p m)

def ExistsLevelLogBlowupData : Prop := ExistsPrincipalLogResolutionExtendingFaithful.{u} p m → ∀ c : LevelExtensionData.{u} p m,
  ∃ (Vs0 Vs1 V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K), LevelLogBlowupData c Vs0 Vs1 V0a Ja

def ExistsComponentIdealData : Prop := ExistsPrincipalLogResolutionExtendingCharZero.{u} p m → ExistsLogResolutionTrivialOverSncOpen.{u} p → ∀ c : LevelExtensionData.{u} p m, ∀ Vs0 Vs1 V0a Ja, LevelLogBlowupData c Vs0 Vs1 V0a Ja →
  ∀ O ∈ c.D 0, ∃ (KH : Type u) (_ : Field KH) (_ : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH)
    (FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH), ComponentIdealData c V0a Ja O ρ FH j0 MM

def ExistsComponentSncBlowupData : Prop := ∀ c : LevelExtensionData.{u} p m, ∀ Vs0 Vs1 V0a Ja, LevelLogBlowupData c Vs0 Vs1 V0a Ja →
  (∀ O ∈ c.D 0, ∃ (KH : Type u) (_ : Field KH) (_ : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH)
    (FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH), ComponentIdealData c V0a Ja O ρ FH j0 MM) →
  ∃ Wb Vb : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, ComponentSncBlowupData c V0a Ja Wb Vb

def ExistsQuotientLevelData : Prop := ∀ c : LevelExtensionData.{u} p m, ∀ Vs0 Vs1 V0a Ja, LevelLogBlowupData c Vs0 Vs1 V0a Ja → ∀ Wb Vb,
  ComponentSncBlowupData c V0a Ja Wb Vb → ∃ (a' b' : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (W'' V'' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (s : ℚ),
    QuotientLevelData c Vb a' b' W'' V'' s

def ExistsExtendingBlowupOfQuotientLevelData : Prop := ExistsPrincipalLogResolutionExtendingFaithful.{u} p m → ∀ c : LevelExtensionData.{u} p m, ∀ Vs0 Vs1 V0a Ja, LevelLogBlowupData c Vs0 Vs1 V0a Ja →
  ∀ Wb Vb, ComponentSncBlowupData c V0a Ja Wb Vb → ∀ a' b' W'' V'' s, QuotientLevelData c Vb a' b' W'' V'' s → ExistsExtendingBlowup c

def SaturationOfExistsExtendingBlowup : Prop := (∀ c : LevelExtensionData.{u} p m, ExistsExtendingBlowup c) → ExistsPrincipalLogResolutionExtendingOfPrincipal.{u} p (m + 1)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
