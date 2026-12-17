import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def levelQuotientNum (X : PointSpace k K) (a c : IdealSheaf k K) (r : ℕ) : IdealSheaf k K :=
  idealMul (idealPow (pullback X a) r) (idealPow c r)

def levelQuotientDen (X : PointSpace k K) (π a b c : IdealSheaf k K) (r ν n₃ : ℕ) : IdealSheaf k K :=
  idealAdd (idealMul (idealPow (pullback X a) r) (idealPow (pullback X π) (r * ν)))
    (idealMul (idealPow c r) (idealMul (idealPow (pullback X b) r) (idealPow (pullback X π) n₃)))

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ExistsHypersurfaceFrame : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH), IsResidueMap O ρ →
    TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH ∧
    ∃ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH ∧ IsAdmissibleFrame p true FH ∧
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData FH (traceDivisors F D O ρ) ∧ IsFiberSaturated FH (traceDivisors F D O ρ)

def AdmissibleIdealPullbackToComponent : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH), IsResidueMap O ρ →
  ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
  ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X J →
    FH.IsAdmissibleIdeal FH.X (pullbackAlong W O ρ (pullback F.X J)) ∧
    (∀ R ∈ W, R ≤ O → IsPrincipalAt (pullback F.X J) R → IsPrincipalAt (pullbackAlong W O ρ (pullback F.X J)) (residueSubalgebra O ρ R)) ∧
    ∀ (a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (x : ℝ), F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
      sublevelSet FH (pullbackAlong W O ρ (pullback F.X a)) (pullbackAlong W O ρ (pullback F.X b)) x ⊆
        {w' | ∃ w ∈ sublevelSet F a b x, PointOverResidue O ρ w w'}

def ExistsMinQuotientAdmissibleIdeals : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ Wa : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel Wa →
  ∀ a b c : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → IsCoherentIdeal Wa c → IsCosupportedIn Wa c (pullback F.X F.π) →
  ∀ r n₃ ν : ℕ, 0 < r →
    ∃ a' b' : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X a' ∧ F.IsAdmissibleIdeal F.X b' ∧
      (∀ w ∈ F.normSphere, 0 < idealNorm F.X b' w ∧
        idealNorm F.X a' w = (min (idealNorm F.X a w / (Real.exp (-((n₃ : ℝ) / r)) * idealNorm F.X b w))
          (idealNorm Wa c w / Real.exp (-(ν : ℝ)))) ^ r * idealNorm F.X b' w) ∧
      ∀ W' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W' → (∀ R' ∈ W', ∃ R ∈ Wa, Dominates R' R) → ∀ R' ∈ W',
        IsPrincipalAt (pullback Wa (levelQuotientNum F.X a c r)) R' → IsPrincipalAt (pullback Wa (levelQuotientDen F.X F.π a b c r ν n₃)) R' →
        IsPrincipalAt (pullback F.X a') R' ∧ IsPrincipalAt (pullback F.X b') R'

def SncOfLogBlowupNearComponents : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ (W V₀ V₁ V₂ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (C : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)),
    F.IsBlowupModel W → (∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) (fun i => D i.succ) R) →
    (∀ R ∈ V₂, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) → (∀ R ∈ V₂, IsPrincipalAt (pullback F.X F.π) R) →
    (∃ W₂, F.IsBlowupModel W₂ ∧ IsOpenSubspace V₂ W₂) →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) (fun i => D i.succ) V₂ V₁ →
    IsOpenSubspace V₀ W → IsOpenSubspace V₀ V₁ → IsTubeNeighborhood F V₀ C →
    (∀ w ∈ F.normSphere, (∃ O ∈ D 0, w.R = O) → w ∈ C) →
    ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R

def ExtendsOfLogBlowupOpens : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ (W V₀ V₁ V₂ Wa Wb Vb N Vs Vs1 : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (C₁ C₂ : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)),
    F.IsBlowupModel W → F.IsBlowupModel Wa → F.IsBlowupModel Wb → (∀ R' ∈ Wb, ∃ R ∈ Wa, Dominates R' R) → IsOpenSubspace Vb Wb →
    IsOpenSubspace N Wa → (∀ R ∈ N, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R) →
    (∀ R ∈ Vs, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R) →
    (∃ Ws, F.IsBlowupModel Ws ∧ IsOpenSubspace Vs Ws) →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) (fun i => D i.succ) Vs Vs1 → IsOpenSubspace N Vs1 →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D N {R' ∈ Wb | ∃ T ∈ N, Dominates R' T} →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D Vb V₂ → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) (fun i => D i.succ) V₂ V₁ →
    IsOpenSubspace V₀ W → IsOpenSubspace V₀ V₁ → IsTubeNeighborhood F V₀ C₁ → IsTubeNeighborhood F N C₂ →
    ExtendsSncStructureNear F D W Vs (C₁ ∩ C₂)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]
def IntegralClosurePowCoherent : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (H : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    IsNormalVariety H → IsQuasiProjective H → ∀ j₀ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsCoherentIdeal H j₀ → ∀ d : ℕ,
      IsCoherentIdeal H (fun R => idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K))) ∧
      ∀ R ∈ H, idealIntegralClosure R (idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K))) =
        idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K))
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
