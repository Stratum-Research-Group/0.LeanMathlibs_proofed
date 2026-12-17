import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def closureOfPoint {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (O : Subalgebra k K) : Closeds S :=
  ⟨closure {x | M.point x = O}, isClosed_closure⟩

def IsSncAtOfIsStrictNormalCrossingsFamilyAt (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S W : Scheme.{u}) [IsIntegral S] [IsIntegral W] (M : FunctionFieldModel S k K)
    (M' : FunctionFieldModel W k K) (ν : W ⟶ S) (P : S.IdealSheafData) {N : ℕ} (e : Fin N → Subalgebra k K),
    IsFunctionFieldCompatible M M' ν → (∀ w, Dominates (M'.point w) (M.point (ν.base w))) → Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S → Function.Injective e →
    (∀ j, e j ∈ M.pointSpace ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (e j) ∧ (1 : K) ∈ M.idealOfSheaf P (e j)) →
    (∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace) →
    ∀ (m : ℕ) (D : Fin m → Set (Subalgebra k K)), (⋃ i, D i) = Set.range e →
    ∀ w : W, (∃ (q : ℕ) (V : Fin q → Closeds W), (⋃ j, (V j : Set W)) = ν.base ⁻¹' (P.support : Set S) ∧
        IsStrictNormalCrossingsFamilyAt W (Fin.append V (strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)))) w) →
      IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback M.pointSpace (M.idealOfSheaf P)) D) (M'.point w) ∧
      ∀ j, M'.point w ≤ e j → w ∈ strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)) j

def NormalizedBlowupOfRegularBlowup (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S W : Scheme.{u}) [IsIntegral S] [IsIntegral W] (M : FunctionFieldModel S k K)
    (ν : W ⟶ S) (J : S.IdealSheafData), J ≠ ⊥ → Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J →
    (∀ w, IsRegularLocalRing (W.presheaf.stalk w)) → (∀ x, IsIntegrallyClosed (M.point x)) →
    ∃ M' : FunctionFieldModel W k K, IsFunctionFieldCompatible M M' ν ∧ (∀ w, Dominates (M'.point w) (M.point (ν.base w))) ∧
      M'.pointSpace = normalizedBlowup M.pointSpace (M.idealOfSheaf J) ∧ ∀ w, (ν.base w : S) ∉ (J.support : Set S) → M'.point w = M.point (ν.base w)

def MaximalIdealComapLeOfMem (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (S : Scheme.{u}) [IsIntegral S]
    (M : FunctionFieldModel S (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (I : S.IdealSheafData),
    (∀ x, ((p : ℕ) : K) ∈ M.idealOfSheaf I (M.point x) ∧ ∀ i, algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K (p.parameters i) ∈ M.idealOfSheaf I (M.point x)) →
    (Desingularization.Blowup.specIdealSheaf (maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))).comap M.s ≤ I

def IsCompleteFFiniteBase (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : Prop :=
  IsAdicComplete (maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∧
    ∃ _ : CharP (ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (p : ℕ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite (p : ℕ) (ResidueField (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))

def MemClosureOfPointIffLe (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K) (O : Subalgebra k K), O ∈ M.pointSpace →
    ∀ x : S, x ∈ closureOfPoint M O ↔ M.point x ≤ O

def StalkIdealIsPrincipalOfIsEffectiveCartier : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I → ∀ x, (stalkIdeal I x).IsPrincipal

def StalkIdealIsPrincipalOfIsIsoBlowup : Prop :=
  ∀ (X W : Scheme.{u}) (ν : W ⟶ X) (J : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J → ∀ U : X.Opens, IsIso (ν ∣_ U) →
    ∀ x ∈ U, (stalkIdeal J x).IsPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
