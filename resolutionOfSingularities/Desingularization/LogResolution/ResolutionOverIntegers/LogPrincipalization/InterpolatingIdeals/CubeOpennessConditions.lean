import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable (k : Type u) [CommRing k]

def IsAdmissibleIdealPullToCube : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
    [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (μ : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (I : IdealSheaf k K),
    IsCubeFrame F 1 μ F' → F.IsAdmissibleIdeal F.X I → F'.IsAdmissibleIdeal F'.X (pullToExtension F.X I)

def CubeOfOpenIsOpen : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (μ : K')
  (F' : EquivariantBoundaryVariety k K' (j + 1)) (I : IdealSheaf k K) (U : PointSpace k K),
  IsCubeFrame F 1 μ F' → F.IsAdmissibleIdeal F.X I → IsOpenSubspace U (normalizedBlowup F.X I) → F.G.IsCoveredByHomogeneousCharts U →
  (∀ R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ, IsLocalSubalgebra (comapBase (K := K) R') ∧
    ∃ R ∈ normalizedBlowup F.X I, Dominates (comapBase (K := K) R') R) ∧
  cube U (pullback F.X F.π) 1 μ =
    {R' | R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ ∧ ∃ R ∈ U, Dominates (comapBase (K := K) R') R} ∧
  IsOpenSubspace (cube U (pullback F.X F.π) 1 μ) (cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ) ∧
  F'.G.IsCoveredByHomogeneousCharts (cube U (pullback F.X F.π) 1 μ)

def BoundaryInIdealPowLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V : PointSpace k K) (Jc m' : IdealSheaf k K) (n : ℕ), F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → IsInvertibleMonomialIdeal F V Jc → IsCoherentIdeal V m' → F.G.IsHomogeneousIdeal V m' →
  (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m' R) →
  IsOpenSubspace {R | R ∈ normalizedBlowup V m' ∧ pullback F.X F.π R ⊆ pullback V (idealPow Jc n) R} (normalizedBlowup V m') ∧
    F.G.IsCoveredByHomogeneousCharts {R | R ∈ normalizedBlowup V m' ∧ pullback F.X F.π R ⊆ pullback V (idealPow Jc n) R}

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
