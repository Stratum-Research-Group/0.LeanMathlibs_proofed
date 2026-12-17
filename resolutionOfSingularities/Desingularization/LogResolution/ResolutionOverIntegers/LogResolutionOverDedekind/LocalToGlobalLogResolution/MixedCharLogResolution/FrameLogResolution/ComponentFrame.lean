import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogResolutionScheme
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.Realizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

def IsResidueMap (O : Subalgebra k K) (ρ : O →ₐ[k] KH) : Prop :=
  Function.Surjective ρ ∧ ∀ x : O, ρ x = 0 ↔ ¬ IsUnitIn O (x : K)

def residueSubalgebra (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (R : Subalgebra k K) : Subalgebra k KH :=
  (R.comap O.val).map ρ

def componentClosure (W : PointSpace k K) (O : Subalgebra k K) (ρ : O →ₐ[k] KH) : PointSpace k KH :=
  {S | ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ W ∧ A ≤ O ∧
    S ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (residueSubalgebra O ρ A)}

def componentPart (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (V : PointSpace k K) : PointSpace k KH :=
  {S | ∃ R ∈ V, R ≤ O ∧ S = residueSubalgebra O ρ R}

def traceDivisors {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (O : Subalgebra k K)
    (ρ : O →ₐ[k] KH) : Fin m → Set (Subalgebra k KH) :=
  fun i => {S | ∃ R ∈ F.X, (1 : K) ∈ F.π R ∧ R ≤ O ∧ (∃ O' ∈ D i.succ, O' ≠ O ∧ R ≤ O') ∧ S = residueSubalgebra O ρ R ∧
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra S}

def IsComponentFrame {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) (O : Subalgebra k K) (ρ : O →ₐ[k] KH)
    (FH : EquivariantBoundaryVariety k KH 0) : Prop :=
  FH.X = normalizedClosure W O ρ ∧ (∀ S ∈ FH.X, FH.π S = pullbackAlong W O ρ (pullback F.X F.π) S) ∧ FH.p = F.p

def IsComponentFiberSaturated {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) : Prop :=
  IsRealizedByNormalScheme F

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def separatingIdeal (O O' : Subalgebra k K) : IdealSheaf k K := idealAdd (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O}) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O'})

def levelOpen {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (a b : IdealSheaf k K) (r n : ℕ) : PointSpace k K :=
  {R | R ∈ V ∧ pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R =
    pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R}

end

section
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ExistsResidueMap : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O →
    ∃ (KH : Type u) (_ : Field KH) (_ : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
      IsResidueMap O ρ

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
