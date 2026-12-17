import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterAndTransferConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CoherentTiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable (k : Type u) [CommRing k]

def PrincipalOfNormPowEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (W : PointSpace k K) (J : IdealSheaf k K)
  (R : Subalgebra k K) (m : K) (D : ℕ), IsNormalVariety W → IsCoherentIdeal W J → R ∈ W → m ∈ R → m ≠ 0 → 0 < D →
  (∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → idealNorm W J w ^ D = w.v m) → IsPrincipalAt J R

def IdealNormEqGeneratorNorm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O' : PointSpace k K) (J L : IdealSheaf k K)
  (R : Subalgebra k K) (g : K) (w : LocalSeminorm k K), IsNormalVariety O' → IsCoherentIdeal O' J → IsCoherentIdeal O' L → R ∈ normalizedBlowup O' J →
  pullback O' L R = spanIn R {g} → w.IsCentredAt R → idealNorm O' L w = w.v g

def IdealNormPullbackEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O' : PointSpace k K) (J L : IdealSheaf k K)
  (R : Subalgebra k K), IsNormalVariety O' → IsCoherentIdeal O' J → IsCoherentIdeal O' L → R ∈ normalizedBlowup O' J →
  (IsCoherentIdeal (normalizedBlowup O' J) (pullback O' L) ∧ IsNormalVariety (normalizedBlowup O' J)) ∧
    ∀ w : LocalSeminorm k K, w.IsCentredAt R → idealNorm (normalizedBlowup O' J) (pullback O' L) w = idealNorm O' L w

def GeneratorRadicalContainsBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X O' : PointSpace k K) (J L π : IdealSheaf k K)
  (R : Subalgebra k K) (g : K), IsNormalVariety X → IsOpenSubspace O' X → IsCoherentIdeal O' J → IsCoherentIdeal O' L → R ∈ normalizedBlowup O' J →
  IsCosupportedIn O' L (pullback X π) → pullback O' L R = spanIn R {g} → g ∈ R ∧ g ≠ 0 ∧ pullback X π R ⊆ radicalIn R {g}

def PrincipalIffPowPrincipal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O' : PointSpace k K) (J L : IdealSheaf k K)
  (R : Subalgebra k K) (D : ℕ), IsNormalVariety O' → IsCoherentIdeal O' J → IsCoherentIdeal O' (idealPow L D) → R ∈ normalizedBlowup O' J → 1 ≤ D →
  (IsPrincipalAt (pullback O' L) R ↔ IsPrincipalAt (pullback O' (idealPow L D)) R)
end

def TransferNormAtEveryBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ExistsSncCoordsSameNorms Vp Λ kb hB

def TubesAtEveryBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent Vp Λ kb hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
