import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ)

def TorsorBlowupDescendsToLogBlowup : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Vp : PointSpace Λ K') (mp : IdealSheaf Λ K'),
  F.IsBlowupModel W → IsOpenSubspace Vt W → Vt.Nonempty → F.G.IsCoveredByHomogeneousCharts Vt → (∀ R ∈ Vt, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → 0 < r →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F Vt Nn Dd → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F Vt Nn Dd r T F' →
  IsCoherentIdeal F'.X mp → F'.G.IsHomogeneousIdeal F'.X mp → (∀ R' ∈ F'.X, IsMonomialIdealAt F'.π mp R') →
  IsOpenSubspace Vp (normalizedBlowup F'.X mp) → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ l : ℤ, ∀ R' ∈ Vp, IsMonomialIdealAt (pullback F'.X F'.π) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal F'.G l) R') ∧
  IsLogBlowup (pullback F'.X F'.π) Vp (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)) ∧
  ∃ m A, IsCoherentIdeal Vt m ∧ F.G.IsHomogeneousIdeal Vt m ∧ (∀ R ∈ Vt, IsMonomialIdealAt (pullback F.X F.π) m R) ∧ IsOpenSubspace A (normalizedBlowup Vt m) ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)) = A

def CubeIsFrameOverBase : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field K''] [Algebra Λ K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower Λ K K''] [IsScalarTower Λ K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety Λ K 0), BoundaryContainsParameters F₀ t → ∀ (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (c₀ : ℕ) (μ : K''), 0 < c₀ →
  (∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) →
  Transcendental K' μ →
  IntermediateField.adjoin K' {μ} = ⊤ →
  ∃ X'' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ (l + 1) K'', X''.F.X = cube X'.F.X X'.F.π c₀ μ ∧
    X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
