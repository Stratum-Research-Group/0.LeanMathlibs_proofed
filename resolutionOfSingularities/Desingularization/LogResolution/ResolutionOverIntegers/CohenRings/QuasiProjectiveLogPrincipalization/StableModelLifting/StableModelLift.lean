import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def StableModelOfBaseLiftsToVariety : Prop := FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
    (F : InvertibleBoundaryVariety k K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties k) (hM : ModelProperties k), IsQuasiProjectivePrincipalBoundary k p t F →
    ∀ (b : BaseGermData k p κ t K) (I : IdealSheaf k K), IsBaseIn F.toEquivariantBoundaryVariety b I → ∀ rB : CubeStableModel b.V t b.B b.T 0, ∃ r : StableModel F.toEquivariantBoundaryVariety,
      ∀ u : CubeNormSphere b.T 0, HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b r.1 rB.1 u ∧ ∀ cB : IdealSheaf k (b.T.Kf 0),
        (IsSeenMonomiallyAt (b.T.X' 0).F cB rB.1 u.1 → IsSeenMonomiallyAt (b.T.X' 0).F cB (pullToExtension (K' := b.T.Kf 0) F.X r.1) u.1)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
