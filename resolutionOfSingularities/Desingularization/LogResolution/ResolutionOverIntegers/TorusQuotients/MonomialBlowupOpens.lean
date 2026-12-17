import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u
variable (k : Type u) [CommRing k]

def CubeOpenInMonomialBlowupOfMonomialClosure : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (c₀ : ℕ) (μ : K'') (G'' : TorusGrading k K'' (l + 1)) (M : IdealSheaf k K),
  0 < c₀ → Transcendental K' μ → IntermediateField.adjoin K' {μ} = ⊤ → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → μ ∈ G''.pc (Fin.snoc 0 1) →
  IsCoherentIdeal F₀.X M → (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) →
  (∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π c₀ R)) →
  ∃ I, IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I ∧
    (∀ R' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ),
      IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I R') ∧
    IsOpenSubspace (cube X'.F.X X'.F.π c₀ μ) (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) I)

def RadiusTorsorOpenInMonomialBlowupOfMonomialClosure : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (G'' : TorusGrading k K'' (l + 1))
  (a d : ℕ) (b : Fin l → ℤ) (M : IdealSheaf k K),
  0 < r → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) → IsCoherentIdeal X'.F.X Nn → IsCoherentIdeal X'.F.X Dd → X'.F.G.IsHomogeneousIdeal X'.F.X Nn →
  X'.F.G.IsHomogeneousIdeal X'.F.X Dd → (∀ R ∈ X'.F.X, Nn R ⊆ Dd R) →
  (∀ R ∈ X'.F.X, (∃ m ∈ boundaryMonoid X'.F.π R, Nn R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid X'.F.π R, Dd R = spanIn R {m}) →
  0 < d → (∀ w' ∈ X'.F.tube X'.F.X,
    (idealNorm X'.F.X Nn w' / idealNorm X'.F.X Dd w') ^ d = idealNorm X'.F.X X'.F.π w' ^ a * ∏ i, w'.v (X'.v i) ^ b i) →
  Transcendental K' T → IntermediateField.adjoin K' {T} = ⊤ →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → T ∈ G''.pc (Fin.snoc 0 1) →
  IsCoherentIdeal F₀.X M → (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) →
  (∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π a R)) →
  ∃ I, IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I ∧
    (∀ R' ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T),
      IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I R') ∧
    IsOpenSubspace (radiusTorsorOfIdeals X'.F.G X'.F.X Nn Dd r T)
      (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)) I)

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
def cubeBlowupIdeal (Y : PointSpace k K') (I₀ : IdealSheaf k K') (X₀ : PointSpace k K) (M : IdealSheaf k K) (μ : K'') : IdealSheaf k K'' :=
  idealMul (pullToExtension Y I₀) (cubeIdeal X₀ M 1 μ)
def radiusTorsorIdeal (X₀ : PointSpace k K) (M : IdealSheaf k K) {l : ℕ} (w : Fin l → K'') (T : K'') (e : ℕ) (b : Fin l → ℤ) : IdealSheaf k K'' :=
  fun R => spanIn R ({T ^ e * ∏ i, w i ^ (-b i).toNat} ∪ (fun f => f * ∏ i, w i ^ (b i).toNat) '' pullToExtension X₀ M R)
def radiusTorsorBlowupIdeal (Y : PointSpace k K') (I₀ : IdealSheaf k K') (X₀ : PointSpace k K) (M : IdealSheaf k K) {l : ℕ} (w : Fin l → K'') (T : K'')
    (e : ℕ) (b : Fin l → ℤ) : IdealSheaf k K'' :=
  idealMul (pullToExtension Y I₀) (radiusTorsorIdeal X₀ M w T e b)
end

variable (k : Type u) [CommRing k]

def CubeOpenInBlowupOfCubeIdeal : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (c₀ : ℕ) (μ : K'') (G'' : TorusGrading k K'' (l + 1)) (M : IdealSheaf k K)
  (I₀ : IdealSheaf k K'),
  0 < c₀ → Transcendental K' μ → IntermediateField.adjoin K' {μ} = ⊤ → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → μ ∈ G''.pc (Fin.snoc 0 1) →
  IsCoherentIdeal (prodAffineSpace F₀.X X'.v) I₀ → X'.F.G.IsHomogeneousIdeal (prodAffineSpace F₀.X X'.v) I₀ →
  (∀ R' ∈ prodAffineSpace F₀.X X'.v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π X'.v) I₀ R') → IsOpenSubspace X'.F.X (normalizedBlowup (prodAffineSpace F₀.X X'.v) I₀) →
  IsCoherentIdeal F₀.X M → (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) →
  (∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π c₀ R)) →
  IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ)) (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
      (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) ∧
    IsOpenSubspace (cube X'.F.X X'.F.π c₀ μ) (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
      (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ))

def RadiusTorsorOpenInBlowupOfTorsorIdeal : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (G'' : TorusGrading k K'' (l + 1))
  (a d : ℕ) (b : Fin l → ℤ) (M : IdealSheaf k K) (I₀ : IdealSheaf k K'),
  0 < r → (∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) → IsCoherentIdeal X'.F.X Nn → IsCoherentIdeal X'.F.X Dd → X'.F.G.IsHomogeneousIdeal X'.F.X Nn →
  X'.F.G.IsHomogeneousIdeal X'.F.X Dd → (∀ R ∈ X'.F.X, Nn R ⊆ Dd R) →
  (∀ R ∈ X'.F.X, (∃ m ∈ boundaryMonoid X'.F.π R, Nn R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid X'.F.π R, Dd R = spanIn R {m}) →
  0 < d → (∀ w' ∈ X'.F.tube X'.F.X,
    (idealNorm X'.F.X Nn w' / idealNorm X'.F.X Dd w') ^ d = idealNorm X'.F.X X'.F.π w' ^ a * ∏ i, w'.v (X'.v i) ^ b i) →
  Transcendental K' T → IntermediateField.adjoin K' {T} = ⊤ →
  (∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0)) → T ∈ G''.pc (Fin.snoc 0 1) →
  IsCoherentIdeal (prodAffineSpace F₀.X X'.v) I₀ → X'.F.G.IsHomogeneousIdeal (prodAffineSpace F₀.X X'.v) I₀ →
  (∀ R' ∈ prodAffineSpace F₀.X X'.v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π X'.v) I₀ R') → IsOpenSubspace X'.F.X (normalizedBlowup (prodAffineSpace F₀.X X'.v) I₀) →
  IsCoherentIdeal F₀.X M → (∀ R ∈ F₀.X, IsMonomialIdealAt F₀.π M R) →
  (∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π a R)) →
  IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b) ∧
    G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b) ∧
    IsOpenSubspace (radiusTorsorOfIdeals X'.F.G X'.F.X Nn Dd r T) (normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
