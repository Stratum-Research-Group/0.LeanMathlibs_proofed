import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Set Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (GermTransfersToBase)

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  {m : ℕ} (t : Fin m → Λ)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermData (K : Type u) [Field K] [Algebra Λ K] where
  O : Type u
  [instCommRing : CommRing O]
  [charP : CharP O p]
  [perf : PerfectRing O p]
  V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O
  B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K
  T : CubeTower B.F
  ax : BaseGermAxioms V t B T
  good : IsGoodPerfectValuation Λ p κ t V B
  ok : IsAdmissibleBase Λ p t B

attribute [instance] Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermData.instCommRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermData.charP Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermData.perf

variable {Λ p κ t} {K : Type u} [Field K] [Algebra Λ K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.baseSphereInclusion (b : BaseGermData Λ p κ t K) (u : CubeNormSphere b.T 0) : LocalSeminorm Λ K := restrictToSubfield u.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsBaseIn (F : EquivariantBoundaryVariety Λ K 0) (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K) : Prop :=
  F.IsAdmissibleIdeal F.X I ∧ IsOpenSubspace b.B.F.X (normalizedBlowup F.X I) ∧ ∀ R ∈ b.B.F.X, b.B.F.π R = pullback F.X F.π R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.HasCommonNormalizedBlowupCenter (F : EquivariantBoundaryVariety Λ K 0) (b : BaseGermData Λ p κ t K) (c : IdealSheaf Λ K) (cB : IdealSheaf Λ (b.T.Kf 0)) (u : CubeNormSphere b.T 0) :
    Prop :=
  ∃ R ∈ normalizedBlowup F.X c, (baseSphereInclusion b u).IsCentredAt R ∧ mapToExtensionField (K' := b.T.Kf 0) R ∈ normalizedBlowup (b.T.X' 0).F.X cB ∧
    u.1.IsCentredAt (mapToExtensionField (K' := b.T.Kf 0) R)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TransferToAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    GermTransfersToBase (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM) (fun GB => ∃ b : BaseGermData Λ p κ t K, GB = cubeTowerGerm b.ax)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncBaseNearCompact : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (s₀ : StableModel F.toEquivariantBoundaryVariety) (n : ℕ) (a : Fin n → RationalIdeal F.toEquivariantBoundaryVariety) (C : Set (NormSphere F.toEquivariantBoundaryVariety)), @IsCompact _ (NormSphere.topology F.toEquivariantBoundaryVariety) C →
      C ⊆ (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).See (i := 0) s₀ ((germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).one 0) →
      (∀ l, C ⊆ (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).See (i := 0) s₀ (a l)) →
      ∃ (s' : StableModel F.toEquivariantBoundaryVariety) (B₀ : PointSpace Λ K), IsNormalVariety B₀ ∧ IsOpenSubspace B₀ (normalizedBlowup F.X s'.1) ∧
        (∀ R ∈ B₀, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X s'.1) R ∧ ∀ l, IsPrincipalAt (pullback F.X (a l).J) R) ∧
        C ⊆ @interior _ (NormSphere.topology F.toEquivariantBoundaryVariety) {w | w.1 ∈ F.tube B₀} ∧ C ⊆ Desingularization.Patching.UniformizationData.equivLocus (G := (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM)) (i := 0) s' s₀

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsBaseOnSncOpenOfModel : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (I : IdealSheaf Λ K) (B₀ : PointSpace Λ K), F.IsAdmissibleIdeal F.X I → IsNormalVariety B₀ → IsOpenSubspace B₀ (normalizedBlowup F.X I) →
      (∀ R ∈ B₀, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → ∀ N : ℕ, 1 ≤ N →
      ∃ B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K, B.F.X = B₀ ∧ B.N = N ∧ IsAdmissibleBase Λ p t B ∧ ∀ R ∈ B₀, B.F.π R = pullback F.X F.π R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseSphereInclusionMemNormSphere : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ u : CubeNormSphere b.T 0, baseSphereInclusion b u ∈ F.normSphere

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseSphereInclusionContinuous : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I →
      @Continuous (CubeNormSphere b.T 0) (LocalSeminorm Λ K) (CubeNormSphere.topology b.T 0) F.topology (baseSphereInclusion b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseSphereInclusionInjective : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K), Function.Injective (baseSphereInclusion b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TubeNormSphereSubsetRangeBaseInclusion : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ w ∈ F.normSphere, w ∈ F.tube b.B.F.X → ∃ u : CubeNormSphere b.T 0, baseSphereInclusion b u = w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PullbackStableOnBaseOfContainsPow : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ a : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X a →
      (∀ R ∈ F.X, idealPow F.π (b.B.N - 1) R ⊆ a R) → IsStableOnCube b.V t b.B b.T 0 (pullToExtension (K' := b.T.Kf 0) F.X a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseIdealNormEqIdealNorm : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ a : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X a → ∀ u : CubeNormSphere b.T 0,
      idealNorm (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X a) u.1 = idealNorm F.X a (baseSphereInclusion b u)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UnitIdealSeenOnBase : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ u : CubeNormSphere b.T 0, IsSeenMonomiallyAt (b.T.X' 0).F unitIdeal unitIdeal u.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalOnBaseIsSeen : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ (cB : IdealSheaf Λ (b.T.Kf 0)) (a : IdealSheaf Λ K) (u : CubeNormSphere b.T 0),
      F.IsAdmissibleIdeal F.X a → (∀ R ∈ b.B.F.X, IsPrincipalAt (pullback F.X a) R) → IsSeenMonomiallyAt (b.T.X' 0).F cB unitIdeal u.1 →
      IsSeenMonomiallyAt (b.T.X' 0).F cB (pullToExtension (K' := b.T.Kf 0) F.X a) u.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormalizedBlowupCenterAgreesWithBase : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ u : CubeNormSphere b.T 0, HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b I unitIdeal u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsModelAgreeingWithBaseBlowup : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (t₀ s' : StableModel F.toEquivariantBoundaryVariety), ∃ t'' : StableModel F.toEquivariantBoundaryVariety,
      (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).See (i := 0) t₀ ((germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).idl (i := 0) s') ⊆ Desingularization.Patching.UniformizationData.equivLocus (G := (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM)) (i := 0) t'' t₀ ∧
      ∀ b : BaseGermData Λ p κ t K, IsBaseIn F.toEquivariantBoundaryVariety b s'.1 → ∀ (u : CubeNormSphere b.T 0) (w : NormSphere F.toEquivariantBoundaryVariety), w.1 = baseSphereInclusion b u →
        w ∈ (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).See (i := 0) t₀ ((germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).idl (i := 0) s') →
        HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b t''.1 (pullToExtension (K' := b.T.Kf 0) F.X t''.1) u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.MonomialBoundednessLocalOverBase : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ∀ (b : BaseGermData Λ p κ t K) (I : IdealSheaf Λ K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ (c : StableModel F.toEquivariantBoundaryVariety) (cB : IdealSheaf Λ (b.T.Kf 0)) (a : IdealSheaf Λ K)
      (u : CubeNormSphere b.T 0) (w : NormSphere F.toEquivariantBoundaryVariety), F.IsAdmissibleIdeal F.X a → w.1 = baseSphereInclusion b u → HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b c.1 cB u →
      (IsMonomiallyBoundedAt c a w ↔ IsSeenMonomiallyAt (b.T.X' 0).F cB (pullToExtension (K' := b.T.Kf 0) F.X a) u.1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
