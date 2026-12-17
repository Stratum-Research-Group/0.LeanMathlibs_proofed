import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u
variable (k : Type u) [CommRing k]

def PullToExtensionTrans : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (X₀ : PointSpace k K) (X' : PointSpace k K') (J : IdealSheaf k K) (R'' : Subalgebra k K''),
  IsNormalVariety X₀ → (∀ R' ∈ X', ∃ R ∈ X₀, Dominates (comapBase R') R) → IsLocalSubalgebra R'' →
  (∃ R' ∈ X', Dominates (comapBase R'') R') → pullToExtension X' (pullToExtension X₀ J) R'' = pullToExtension X₀ J R''

def IdealNormPullToExtension : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] (X₀ : PointSpace k K) (X' : PointSpace k K') (J : IdealSheaf k K) (w' : LocalSeminorm k K') (w : LocalSeminorm k K),
  IsNormalVariety X₀ → IsCoherentIdeal X₀ J → (∀ R' ∈ X', IsLocalSubalgebra R' ∧ ∃ R ∈ X₀, Dominates (comapBase R') R) →
  (∃ R' ∈ X', w'.IsCentredAt R') → w'.RestrictsTo w → idealNorm X' (pullToExtension X₀ J) w' = idealNorm X₀ J w

def IdealNormPow : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (W : PointSpace k K) (J : IdealSheaf k K)
  (w : LocalSeminorm k K) (c : ℕ), IsNormalVariety W → IsCoherentIdeal W J → 0 < c → idealNorm W (idealPow J c) w = idealNorm W J w ^ c

def FramePointsLieOverBase : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K'),
  ∀ R' ∈ X'.F.X, IsLocalSubalgebra R' ∧ ∃ R ∈ F₀.X, Dominates (comapBase R') R

def CubeComapBaseMemOfBoundaryUnit : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
  ∀ R' ∈ cube F.X F.π c₀ μ, (1 : K') ∈ pullToExtension F.X F.π R' → comapBase R' ∈ F.X

def CubeOpenInMonomialBlowup : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (c₀ : ℕ) (μ : K'') (G'' : TorusGrading k K'' (l + 1)),
  0 < c₀ → Transcendental K' μ → IntermediateField.adjoin K' {μ} = ⊤ → (∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) →
  (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → μ ∈ G''.pc (Fin.snoc 0 1) →
  ∃ I, IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I ∧
    (∀ R' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ),
      IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I R') ∧
    IsOpenSubspace (cube X'.F.X X'.F.π c₀ μ) (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I)

def RadiusTorsorPointsLieOver : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W V' : PointSpace k K) (N D : IdealSheaf k K) (r : ℕ), F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r →
  IsCoherentIdeal V' N → IsCoherentIdeal V' D → F.G.IsHomogeneousIdeal V' N → F.G.IsHomogeneousIdeal V' D → (∀ R ∈ V', N R ⊆ D R) →
  (∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, N R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, D R = spanIn R {m}) →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ → ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T,
  IsLocalSubalgebra R' ∧ comapBase R' ∈ V'

def IdealNormPosOfMonomialGenerated : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (J : IdealSheaf k K), IsCoherentIdeal F.X J → (∀ R ∈ F.X, ∃ m ∈ boundaryMonoid F.π R, J R = spanIn R {m}) →
  ∀ w ∈ F.tube F.X, 0 < idealNorm F.X J w

def RadiusTorsorOpenInMonomialBlowup : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (G'' : TorusGrading k K'' (l + 1)),
  0 < r → (∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) → IsCoherentIdeal X'.F.X Nn → IsCoherentIdeal X'.F.X Dd → X'.F.G.IsHomogeneousIdeal X'.F.X Nn →
  X'.F.G.IsHomogeneousIdeal X'.F.X Dd → (∀ R ∈ X'.F.X, Nn R ⊆ Dd R) →
  (∀ R ∈ X'.F.X, (∃ m ∈ boundaryMonoid X'.F.π R, Nn R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid X'.F.π R, Dd R = spanIn R {m}) →
  (∃ (a d : ℕ) (b : Fin l → ℤ), 0 < d ∧ ∀ w' ∈ X'.F.tube X'.F.X,
    (idealNorm X'.F.X Nn w' / idealNorm X'.F.X Dd w') ^ d = idealNorm X'.F.X X'.F.π w' ^ a * ∏ i, w'.v (X'.v i) ^ b i) →
  Transcendental K' T → IntermediateField.adjoin K' {T} = ⊤ →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → T ∈ G''.pc (Fin.snoc 0 1) →
  ∃ I, IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I ∧
    (∀ R' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T),
      IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I R') ∧
    IsOpenSubspace (radiusTorsorOfIdeals X'.F.G X'.F.X Nn Dd r T)
      (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
