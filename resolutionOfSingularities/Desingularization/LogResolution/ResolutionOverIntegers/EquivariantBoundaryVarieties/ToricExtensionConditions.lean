import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def extendedGradingPiece {j : ℕ} (G : TorusGrading k K j) (μ : K') (m : Fin (j + 1) → ℤ) : Submodule k K' :=
  ((G.pc (Fin.init m)).map (IsScalarTower.toAlgHom k K K').toLinearMap).map
    (LinearMap.mulLeft k (μ ^ (m (Fin.last j))))

def toricExtensionChart (A : Subalgebra k K) (S : Set K) (c₀ : ℕ) (μ : K') : Subalgebra k K' :=
  normalization (Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
    {x | ∃ s : Fin c₀ → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}))
end

variable (k : Type u) [CommRing k]

def ToricExtensionGradingExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (G : TorusGrading k K j)
  (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∃ G' : TorusGrading k K' (j + 1), G'.pc = extendedGradingPiece G μ

def ToricExtensionDominatesUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ R' ∈ cube F.X F.π c₀ μ,
  IsLocalSubalgebra R' ∧ ∃ R ∈ F.X, Dominates (comapBase R') R ∧ ∀ R₁ ∈ F.X, Dominates (comapBase R') R₁ → R₁ = R

def ToricExtensionIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K')
  (G' : TorusGrading k K' (j + 1)), Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → G'.pc = extendedGradingPiece F.G μ →
  IsNormalVariety (cube F.X F.π c₀ μ) ∧ G'.IsCoveredByHomogeneousCharts (cube F.X F.π c₀ μ) ∧
  ∀ (A : Subalgebra k K) (S : Set K), IsNormalAffineChart A → F.G.IsHomogeneous A → spec A ⊆ F.X → S ⊆ (A : Set K) → (∀ f ∈ S, f ∈ F.G.pc 0) → (∀ R ∈ spec A, F.π R = spanIn R S) →
    IsNormalAffineChart (toricExtensionChart A S c₀ μ) ∧ G'.IsHomogeneous (toricExtensionChart A S c₀ μ) ∧
    spec (toricExtensionChart A S c₀ μ) = {R' | R' ∈ cube F.X F.π c₀ μ ∧ mapToExtensionField A ≤ R'} ∧
    ∀ R' ∈ spec (toricExtensionChart A S c₀ μ), pullToExtension F.X F.π R' = spanIn R' (algebraMap K K' '' S)

def ToricExtensionPreservesIdeals : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K')
  (G' : TorusGrading k K' (j + 1)), Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → G'.pc = extendedGradingPiece F.G μ →
  ∀ J, IsCoherentIdeal F.X J → IsCoherentIdeal (cube F.X F.π c₀ μ) (pullToExtension F.X J) ∧
    (F.G.IsHomogeneousIdeal F.X J → G'.IsHomogeneousIdeal (cube F.X F.π c₀ μ) (pullToExtension F.X J))

def ToricExtensionGoodOfPullUnit : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ R' ∈ cube F.X F.π c₀ μ,
  (1 : K') ∈ pullToExtension F.X F.π R' → IsLogRegular (pullToExtension F.X F.π) R'

def ToricExtensionTubeEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ F' : EquivariantBoundaryVariety k K' (j + 1),
  F'.X = cube F.X F.π c₀ μ → (∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X F.π R') →
  (∀ w' : LocalSeminorm k K', w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F.tube F.X ∧
      idealNorm F.X (idealPow F.π c₀) w ≤ w'.v μ ∧ w'.v μ ≤ 1) ∧
  (∀ w' : LocalSeminorm k K', ∀ w : LocalSeminorm k K, w'.RestrictsTo w → (w' ∈ F'.normSphere ↔ w ∈ F.normSphere ∧ w' ∈ F'.tube F'.X))

def ToricExtensionBlowupComm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ J, F.IsAdmissibleIdeal F.X J →
  normalizedBlowup (cube F.X F.π c₀ μ) (pullToExtension F.X J) = cube (normalizedBlowup F.X J) (pullback F.X F.π) c₀ μ

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
