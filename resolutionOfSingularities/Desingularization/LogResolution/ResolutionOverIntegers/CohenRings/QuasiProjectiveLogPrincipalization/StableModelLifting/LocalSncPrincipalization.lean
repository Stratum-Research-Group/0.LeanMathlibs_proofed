import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

def ExistsLocalSncPrincipalization (F : EquivariantBoundaryVariety Λ K 0) : Prop :=
  NormSphereGermAxioms F → ∀ (s : StableModel F) (J : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X J → ∃ (s' : StableModel F) (V : PointSpace Λ K),
    IsNormalVariety V ∧ IsOpenSubspace V (normalizedBlowup F.X s'.1) ∧
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X J) R ∧ IsPrincipalAt (pullback F.X s'.1) R) ∧
    ∀ w : NormSphere F, IsMonomiallyBoundedAt s J w → (∃ R ∈ V, w.1.IsCentredAt R) ∧ IsMonomiallyBoundedAt s' s.1 w ∧ IsMonomiallyBoundedAt s s'.1 w
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def UniformLocalSncPrincipalization : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F → ExistsLocalSncPrincipalization F.toEquivariantBoundaryVariety
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
