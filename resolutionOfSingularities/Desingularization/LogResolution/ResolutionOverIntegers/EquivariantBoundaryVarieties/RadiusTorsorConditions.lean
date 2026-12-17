import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
def radiusTorsorUnit (m₁ m₂ : K) (r : ℕ) (T : K') : K' := algebraMap K K' (m₂ / m₁) * T ^ r
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
def RadiusTorsorHypotheses {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ) : Prop :=
  F.IsBlowupModel W ∧ IsOpenSubspace V' W ∧ V'.Nonempty ∧ F.G.IsCoveredByHomogeneousCharts V' ∧ 0 < r ∧
  IsCoherentIdeal V' N ∧ IsCoherentIdeal V' D ∧ F.G.IsHomogeneousIdeal V' N ∧ F.G.IsHomogeneousIdeal V' D ∧ (∀ R ∈ V', N R ⊆ D R) ∧
  (∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, N R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, D R = spanIn R {m})
end

variable (k : Type u) [CommRing k]

def RadiusTorsorChartsCover : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ R ∈ V', ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ ∧ R ∈ spec A

def RadiusTorsorRestrictMemSpecOfMemChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ → ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T,
  ∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ → R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) → comapBase R' ∈ spec A

def RadiusTorsorIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ → IsNormalVariety (radiusTorsorOfIdeals F.G V' N D r T)

def RadiusTorsorPullbackIdealDegreeZeroGenerated : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K') (G' : TorusGrading k K' (j + 1)),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ → G'.pc = extendedGradingPiece F.G T →
  IsCoherentIdeal (radiusTorsorOfIdeals F.G V' N D r T) (pullToExtension V' (pullback F.X F.π)) ∧
  G'.IsHomogeneousIdeal (radiusTorsorOfIdeals F.G V' N D r T) (pullToExtension V' (pullback F.X F.π)) ∧
  ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, ∃ A, IsNormalAffineChart A ∧ G'.IsHomogeneous A ∧ R' ∈ spec A ∧ spec A ⊆ radiusTorsorOfIdeals F.G V' N D r T ∧
    ∃ S : Set K', S ⊆ A ∧ (∀ f ∈ S, f ∈ G'.pc 0) ∧ ∀ R'' ∈ spec A, pullToExtension V' (pullback F.X F.π) R'' = spanIn R'' S

def RadiusTorsorGoodOfOneMemPullbackIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ → ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T,
  (1 : K') ∈ pullToExtension V' (pullback F.X F.π) R' → IsLogRegular (pullToExtension V' (pullback F.X F.π)) R'

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
