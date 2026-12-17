import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NoetherianJouanolouTrick
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {M : ℕ}

def unitCombination (s : Fin (M + 1) → K) (z : Fin M → K₁) : Fin (M + 1) → K₁ :=
  Fin.cases ((1 - ∑ i, z i * algebraMap K K₁ (s i.succ / s 0)) / algebraMap K K₁ (s 0))
    (fun i => z i / algebraMap K K₁ (s 0))

def affineTorsorCoord (s : Fin (M + 1) → K) (z : Fin M → K₁) (i a : Fin (M + 1)) : K₁ := unitCombination s z i * algebraMap K K₁ (s a)

def affineTorsorFiberCoords (s : Fin (M + 1) → K) (z : Fin M → K₁) (a : Fin (M + 1)) : Fin M → K₁ := fun i => affineTorsorCoord s z (a.succAbove i) a

def affineTorsorChart (A : Subalgebra Λ K) (s : Fin (M + 1) → K) (z : Fin M → K₁) (a : Fin (M + 1)) : Subalgebra Λ K₁ :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := K₁) A : Set K₁) ∪ Set.range (affineTorsorFiberCoords s z a))

def sectionBasicOpen (X : PointSpace Λ K) (s : Fin (M + 1) → K) (a : Fin (M + 1)) : PointSpace Λ K := {R | R ∈ X ∧ ∀ l, s l / s a ∈ R}

def affineTorsorSpace (X : PointSpace Λ K) (s : Fin (M + 1) → K) (z : Fin M → K₁) : PointSpace Λ K₁ :=
  {R₁ | ∃ a A, IsNormalAffineChart A ∧ spec A = sectionBasicOpen X s a ∧ R₁ ∈ spec (affineTorsorChart A s z a)}
end

variable (Λ : Type u) [CommRing Λ]

def GradingExtendsToPurelyTranscendental : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (G : TorusGrading Λ K jj)
  (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] (M : ℕ) (z : Fin M → K₁)
  (d : Fin M → Fin jj → ℤ), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  ∃ G₁ : TorusGrading Λ K₁ jj, (∀ (l : Fin jj → ℤ) (f : K), f ∈ G.pc l → algebraMap K K₁ f ∈ G₁.pc l) ∧
    ∀ i, z i ∈ G₁.pc (d i)

def AffineTorsorCoordsAlgebraicIndependent : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] (M : ℕ) (s : Fin (M + 1) → K) (z : Fin M → K₁), (∀ i, s i ≠ 0) →
  AlgebraicIndependent K z → ∀ a, AlgebraicIndependent K (affineTorsorFiberCoords s z a)

def AffineTorsorChartSpecEqPreimage [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
  (Q : QuasiProjectiveSections F) (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁]
  (z : Fin Q.M → K₁), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  ∀ (a : Fin (Q.M + 1)) (A : Subalgebra Λ K), IsNormalAffineChart A → spec A = sectionBasicOpen F.X Q.s a →
    IsNormalAffineChart (affineTorsorChart A Q.s z a) ∧
    spec (affineTorsorChart A Q.s z a) = {R₁ | R₁ ∈ affineTorsorSpace F.X Q.s z ∧ ∀ x ∈ A, algebraMap K K₁ x ∈ R₁}

def AffineTorsorIsAffine [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
  (Q : QuasiProjectiveSections F) (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁]
  (z : Fin Q.M → K₁), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  ∃ A₁ : Subalgebra Λ K₁, IsNormalAffineChart A₁ ∧ spec A₁ = affineTorsorSpace F.X Q.s z

def AffineTorsorSurjective [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
  (Q : QuasiProjectiveSections F) (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁]
  (z : Fin Q.M → K₁), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  (∀ R₁ ∈ affineTorsorSpace F.X Q.s z, ∃ R ∈ F.X, Dominates (comapBase R₁) R) ∧
  (∀ R ∈ F.X, ∃ R₁ ∈ affineTorsorSpace F.X Q.s z, Dominates (comapBase R₁) R)

def AffineTorsorPullbackSnc [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj)
  (Q : QuasiProjectiveSections F) (K₁ : Type u) [Field K₁] [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁]
  (z : Fin Q.M → K₁), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal F.π R) → ∀ R₁ ∈ affineTorsorSpace F.X Q.s z, IsStrictNormalCrossingsPrincipal (pullToExtension F.X F.π) R₁

def SncPrincipalOfPolynomialExtension [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (K₁ : Type u) [Field K₁]
  [Algebra K K₁] [Algebra Λ K₁] [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁] (M : ℕ) (w : Fin M → K₁)
  (R : Subalgebra Λ K) (πR : Set K), AlgebraicIndependent K w → (∃ A, IsNormalAffineChart A ∧ R ∈ spec A) →
  (∃ C : LogCoordinates R πR, ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) → (∃ g, πR = spanIn R {g}) →
  ∀ R₁ ∈ spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K₁) R : Set K₁) ∪ Set.range w)), Dominates (comapBase R₁) R →
    (∃ C : LogCoordinates R₁ (spanIn R₁ (algebraMap K K₁ '' πR)), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ g, spanIn R₁ (algebraMap K K₁ '' πR) = spanIn R₁ {g}

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
