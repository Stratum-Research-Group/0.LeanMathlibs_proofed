import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturatedLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsLogResolutionIdealPrincipalBoundary {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) {l : ℕ}
    (I : Fin l → IdealSheaf k K) (J : IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal F.X J ∧ ∀ R ∈ normalizedBlowup F.X J, ((1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) ∧
    IsPrincipalAt (pullback F.X F.π) R ∧ ∀ i, IsPrincipalAt (pullback F.X (I i)) R

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ExistsPrincipalLogResolutionExtendingFaithful (m : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
  ∀ q q' : ℚ, 0 ≤ q → q < q' →
  ∀ Ws Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsSncStructureNear F D (sublevelSet F a b (Real.exp (-(q : ℝ)))) Ws Vs →
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R) →
  ∀ (l : ℕ) (I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IdealsCosupportedInBoundary F I → (∀ i, ∀ R ∈ Vs, IsPrincipalAt (pullback F.X (I i)) R) →
  ∃ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLogResolutionIdealPrincipalBoundary F D I J ∧
    ExtendsSncStructureNear F D (normalizedBlowup F.X J) Vs (sublevelSet F a b (Real.exp (-(q' : ℝ))))

def ExistsPrincipalLogResolutionExtendingOfPrincipal (m : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
  ∀ q q' : ℚ, 0 ≤ q → q < q' →
  ∀ Ws Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsSncStructureNear F D (sublevelSet F a b (Real.exp (-(q : ℝ)))) Ws Vs →
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R) →
  ∀ (l : ℕ) (I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IdealsCosupportedInBoundary F I → (∀ i, ∀ R ∈ Vs, IsPrincipalAt (pullback F.X (I i)) R) →
    (∀ R ∈ F.X, IsPrincipalAt a R ∧ IsPrincipalAt b R ∧ IsPrincipalAt F.π R ∧ ∀ i, IsPrincipalAt (I i) R) →
  ∃ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLogResolutionIdealPrincipalBoundary F D I J ∧
    ExtendsSncStructureNear F D (normalizedBlowup F.X J) Vs (sublevelSet F a b (Real.exp (-(q' : ℝ))))

def PrincipalLogResolutionReducesToPrincipalIdeals (m : ℕ) : Prop := ExistsPrincipalLogResolutionExtendingOfPrincipal.{u} p m → ExistsPrincipalLogResolutionExtendingFaithful.{u} p m

def ExistsPrincipalLogResolutionSaturated : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ (m : ℕ) (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ (l : ℕ) (I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IdealsCosupportedInBoundary F I → ∃ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLogResolutionIdealPrincipalBoundary F D I J

def ExistsPrincipalLogResolutionOfExtending : Prop := (∀ m, ExistsPrincipalLogResolutionExtendingFaithful.{u} p m) → ExistsPrincipalLogResolutionSaturated.{u} p

def MonomiallyBoundedNearOfSncStructure : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ (a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
  ∀ (C : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (Ws Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    IsSncStructureNear F (fun i : Fin 0 => i.elim0) C Ws Vs →
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R) →
  ∃ s₀ : StableModel F, Ws = normalizedBlowup F.X s₀.1 ∧ ∃ O : Set (NormSphere F), @IsOpen _ (NormSphere.topology F) O ∧ (∀ w : NormSphere F, w.1 ∈ C → w ∈ O) ∧
    ∀ w ∈ O, w.1 ∈ F.tube Vs ∧ IsMonomiallyBoundedAt s₀ (fun R => (R : Set K)) w ∧ IsMonomiallyBoundedAt s₀ a w ∧ IsMonomiallyBoundedAt s₀ b w

def ExistsModelMonomiallyBoundedEverywhere : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
  ∀ (a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b →
  ∃ t : StableModel F, ∀ w : NormSphere F, IsMonomiallyBoundedAt t (fun R => (R : Set K)) w ∧ IsMonomiallyBoundedAt t a w ∧ IsMonomiallyBoundedAt t b w

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

def ExistsGluedGermStructure : Prop :=
  ∀ (G : Desingularization.Patching.UniformizationData.{u}), G.CanGlue → G.CanJoin 0 0 →
  ∀ (K : Set (G.L 0)), Desingularization.Patching.UniformizationData.IsSaturated K → Desingularization.Patching.UniformizationData.HasWalls K 0 →
  ∀ (J : G.LogFunctionIndex 0) (ψ : G.QFunction 0) (a' a : ℝ) (s₀ t : G.Str 0), a' < a →
    Desingularization.Patching.UniformizationData.sublevel K ψ a ⊆ G.See s₀ (G.mul J (G.mul ψ.num ψ.den)) →
    K ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den)) →
    ∃ r : G.Str 0, K ⊆ G.See r J ∧ Desingularization.Patching.UniformizationData.sublevel K ψ a' ⊆ Desingularization.Patching.UniformizationData.equivLocus r s₀

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ExistsLogResolutionExtendingOfMonomiallyBounded : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
  ∀ (l : ℕ) (I : Fin l → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IdealsCosupportedInBoundary F I → (∀ i, ∀ R ∈ F.X, IsPrincipalAt (I i) R) →
  ∀ (s₀ s₁ : StableModel F) (Vs : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (C : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)),
    IsOpenSubspace Vs (normalizedBlowup F.X s₀.1) →
    (∀ R ∈ Vs, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) (fun i : Fin 0 => i.elim0) R) →
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X F.π) R) →
    (∀ w : NormSphere F, IsMonomiallyBoundedAt s₁ (fun R => (R : Set K)) w) → C ⊆ F.normSphere →
    (∃ O : Set (NormSphere F), @IsOpen _ (NormSphere.topology F) O ∧ (∀ w : NormSphere F, w.1 ∈ C → w ∈ O) ∧
      ∀ w ∈ O, w.1 ∈ F.tube Vs ∧ IsMonomiallyBoundedAt s₁ s₀.1 w ∧ IsMonomiallyBoundedAt s₀ s₁.1 w) →
  ∃ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLogResolutionIdealPrincipalBoundary F (fun i : Fin 0 => i.elim0) I J ∧
    ExtendsSncStructureNear F (fun i : Fin 0 => i.elim0) (normalizedBlowup F.X J) Vs C

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
