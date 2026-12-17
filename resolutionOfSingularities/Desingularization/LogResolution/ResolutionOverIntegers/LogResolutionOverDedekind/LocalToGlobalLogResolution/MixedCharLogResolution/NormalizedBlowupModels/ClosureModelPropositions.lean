import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

def ExistsNormalSchemeOfBlowupModel (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0), IsRealizedByNormalScheme F →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W →
  ∃ (S : Scheme.{u}) (_ : IsIntegral S) (M : FunctionFieldModel S (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (Iπ : S.IdealSheafData),
    Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S ∧ M.pointSpace = W ∧ ∀ x : S, M.idealOfSheaf Iπ (M.point x) = pullback F.X F.π (M.point x)

def ExistsClosureModelOfIntegrallyClosed (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K), (∀ z, IsIntegrallyClosed (M.point z)) →
  ∀ (x : S) (KH : Type u) [Field KH] [Algebra k KH] (ρ : M.point x →ₐ[k] KH), IsResidueMap (M.point x) ρ →
  ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (ι : Y ⟶ S) (MY : FunctionFieldModel Y k KH), IsClosedImmersion ι ∧
    Set.range ι.base = closure {x} ∧ MY.pointSpace = componentClosure M.pointSpace (M.point x) ρ ∧
    (∀ y, M.point (ι.base y) ≤ M.point x ∧ MY.point y = residueSubalgebra (M.point x) ρ (M.point (ι.base y))) ∧
    ∀ (I : S.IdealSheafData) (y : Y), MY.idealOfSheaf (I.comap ι) (MY.point y) = pullbackAlong M.pointSpace (M.point x) ρ (M.idealOfSheaf I) (MY.point y)

def NormalizationClosureEqNormalizedClosure (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (W : PointSpace k K), IsNormalVariety W → ∀ O ∈ W,
  ∀ (KH : Type u) [Field KH] [Algebra k KH] (ρ : O →ₐ[k] KH), IsResidueMap O ρ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization (componentClosure W O ρ) = normalizedClosure W O ρ

def PullbackPullbackAlongEq (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (W : PointSpace k K), IsNormalVariety W → ∀ O ∈ W,
  ∀ (KH : Type u) [Field KH] [Algebra k KH] (ρ : O →ₐ[k] KH), IsResidueMap O ρ → ∀ I : IdealSheaf k K, IsCoherentIdeal W I →
    ∀ S ∈ normalizedClosure W O ρ, pullback (componentClosure W O ρ) (pullbackAlong W O ρ I) S = pullbackAlong W O ρ I S

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
