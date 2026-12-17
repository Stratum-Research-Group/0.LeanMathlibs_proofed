import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def rationalPowerRatio {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a b : StableRationalIdeal V t B T i) :
    RationalPowerRatio (T.X' i).F where
  num := { J := a.J, D := a.D, pos := a.hD, q := ⟨a.hJ.1, a.hJ.2.1, a.hJ.2.2.1⟩ }
  den := { J := b.J, D := b.D, pos := b.hD, q := ⟨b.hJ.1, b.hJ.2.1, b.hJ.2.2.1⟩ }

def ExistsEquivariantLeaf (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (s : CubeStableModel V t B T i) (J : IdealSheaf k (T.Kf i)), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J →
  (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → False) ∨
  ∃ (s' : CubeStableModel V t B T i) (L : PointSpace k (T.Kf i)), InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' i).F s'.1 L ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) L ∧
    (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → ∃ R ∈ L, w.1.IsCentredAt R) ∧
    (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 → ∀ R ∈ L, w.1.IsCentredAt R →
      IsPrincipalAt (pullback (T.X' i).F.X J) R) ∧
    (∀ R ∈ L, IsPrincipalAt (pullback (T.X' i).F.X s.1) R) ∧
    (∀ w : CubeNormSphere T i, w.1 ∈ (T.X' i).F.tube L → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
      InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' i).F L J' w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J' w.1) ∧
    (∀ w : CubeNormSphere T i, ∀ R ∈ L, w.1.IsCentredAt R → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
      IsPrincipalAt (pullback (T.X' i).F.X J') R → InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' i).F L J' w.1)

def ExistsEquivariantCubeLeafOverWall (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b J : StableRationalIdeal V t B T i) (Ξ : CubeStableModel V t B T (i+1)),
  (∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 → False) ∨
  ∃ (I0 : CubeStableModel V t B T (i+1)) (V0 : PointSpace k (T.Kf (i+1))), InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F I0.1 V0 ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) V0 ∧
    ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X a.J) u.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X b.J) u.1 →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 (pullToExtension (T.X' i).F.X J.J) u.1 →
      (∃ R ∈ V0, u.1.IsCentredAt R ∧ HasLevelDataAt a b w u R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X J.J) R) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Ξ.1 I0.1 u.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F I0.1 Ξ.1 u.1
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

def IsSideLeafResolution {i : ℕ} (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i) (Vs : PointSpace k (T.Kf (i+1))) : Prop :=
  ∃ (sU : CubeStableModel V t B T i) (Ut : PointSpace k (T.Kf i)) (mm0 : IdealSheaf k (T.Kf (i+1))),
    InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' i).F sU.1 Ut ∧ (∀ R ∈ Ut, IsPrincipalAt (pullback (T.X' i).F.X s.1) R) ∧
    (∀ R ∈ Ut, (∃ m₁ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R,
        pullback (T.X' i).F.X (idealPow a.J b.D) R = spanIn R {m₁}) ∧
      ∃ m₂ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R, pullback (T.X' i).F.X (idealPow b.J a.D) R = spanIn R {m₂}) ∧
    (∀ w : CubeNormSphere T i, w.1 ∈ (T.X' i).F.tube Ut → ∀ J', (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J' →
      InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' i).F Ut J' w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J' w.1) ∧
    (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 → ∃ R ∈ Ut, w.1.IsCentredAt R) ∧
    InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0 ∧
    Vs = normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0 ∧
    ∀ R' ∈ Vs, IsPrincipalAt (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) R' ∧
      IsStrictNormalCrossingsPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R'

def SideLeafMonomiallyBounded {i : ℕ} (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i) (Vs : PointSpace k (T.Kf (i+1))) : Prop :=
  ∀ mm : IdealSheaf k (T.Kf (i+1)), InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F Vs mm →
  ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)) (R' : Subalgebra k (T.Kf (i+1))), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 →
    R' ∈ normalizedBlowup (levelUnitLocus T i a b (normalizedBlowup Vs mm)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct (T.X' (i+1)).F.G (a.D * b.D)) → u.1.IsCentredAt R' →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt (T.X' i).F s.1 (comapBase (K := T.Kf i) R') w.1 ∧
    ∀ I : IdealSheaf k (T.Kf i), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I → IsPrincipalAt (pullback (T.X' i).F.X I) (comapBase (K := T.Kf i) R') →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 I w.1
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def ExistsSideLeafOverWall (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i),
  (∀ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 → False) ∨
  ∃ (Is : CubeStableModel V t B T (i+1)) (Vs : PointSpace k (T.Kf (i+1))), InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F Is.1 Vs ∧
    IsSideLeafResolution a b s Vs ∧
    ∀ (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)), LiesOnWall a b w u → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
      (∃ R ∈ Vs, u.1.IsCentredAt R) ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) Is.1 u.1 ∧
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F Is.1 (pullToExtension (T.X' i).F.X s.1) u.1

def SideLeafMonomiallyBoundedOfIsSideLeafResolution (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop :=
  ∀ (i : ℕ) (a b : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T i) (Vs : PointSpace k (T.Kf (i+1))), IsSideLeafResolution a b s Vs →
    SideLeafMonomiallyBounded a b s Vs
end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def ExistsEquivariantLeafForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ExistsEquivariantLeaf V t B T
def ExistsEquivariantCubeLeafOverWallForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ExistsEquivariantCubeLeafOverWall V t B T
def ExistsSideLeafOverWallForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ExistsSideLeafOverWall V t B T
def SideLeafMonomiallyBoundedForAllBases : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → SideLeafMonomiallyBoundedOfIsSideLeafResolution V t B T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
