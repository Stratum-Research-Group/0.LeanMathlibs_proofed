import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def PassesToOpenModel : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (V' : PointSpace k K)
    (F' : EquivariantBoundaryVariety k K j), Nonempty (QuasiProjectiveSections F) → F.IsAdmissibleIdeal F.X J → IsOpenSubspace V' (normalizedBlowup F.X J) → V'.Nonempty →
    F.G.IsCoveredByHomogeneousCharts V' → F'.X = V' → F'.G = F.G → (∀ R ∈ V', F'.π R = pullback F.X F.π R) →
    Nonempty (QuasiProjectiveSections F')

def PassesToCube : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ)
    (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K') (F' : EquivariantBoundaryVariety k K' (j + 1)),
    Nonempty (QuasiProjectiveSections F) → 0 < c₀ → Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
    F'.X = cube F.X F.π c₀ μ → (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) →
    μ ∈ F'.G.pc (Fin.snoc 0 1) →
    Nonempty (QuasiProjectiveSections F')

def PassesToRadiusTorsor : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (V' : PointSpace k K)
    (N D : IdealSheaf k K) (r : ℕ) (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K')
    (F' : EquivariantBoundaryVariety k K' (j + 1)),
    Nonempty (QuasiProjectiveSections F) → F.IsAdmissibleIdeal F.X J → IsOpenSubspace V' (normalizedBlowup F.X J) → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r →
    IsCoherentIdeal V' N → IsCoherentIdeal V' D → F.G.IsHomogeneousIdeal V' N → F.G.IsHomogeneousIdeal V' D →
    Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
    F'.X = radiusTorsorOfIdeals F.G V' N D r T → (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) →
    T ∈ F'.G.pc (Fin.snoc 0 1) →
    Nonempty (QuasiProjectiveSections F')

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
