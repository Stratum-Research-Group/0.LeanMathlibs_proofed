import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NoetherianJouanolouTrick
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

def laurentChart {r : ℕ} (B : Subalgebra Λ K) (z : Fin r → K') : Subalgebra Λ K' :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := K') B : Set K') ∪ Set.range z ∪ {y | ∃ i : Fin r, y = (z i)⁻¹})

def torusFiberCoords {r : ℕ} (x : Fin r → K) (lam : Fin r → K') : Fin r → K' := fun i => lam i / algebraMap K K' (x i)
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def IsLocalEquationChart {jj r : ℕ} (G : TorusGrading Λ K jj) (X : PointSpace Λ K) (π : IdealSheaf Λ K) (E : Fin r → Subalgebra Λ K)
    (α : Fin r → ℕ) (B : Subalgebra Λ K) (x : Fin r → K) : Prop :=
  IsNormalAffineChart B ∧ G.IsHomogeneous B ∧ spec B ⊆ X ∧ (∀ i, x i ∈ B ∧ x i ≠ 0 ∧ ∃ l, x i ∈ G.pc l) ∧
  (∀ R ∈ spec B, π R = spanIn R {∏ i, x i ^ α i}) ∧
  ∀ R ∈ spec B, ∀ i, (R ≤ E i → spanIn R {x i} = {f | f ∈ R ∧ f ∈ nonUnitsIn (E i)}) ∧ (¬ R ≤ E i → IsUnitIn R (x i))

def IsBoundaryDivisorData {jj r N : ℕ} (G : TorusGrading Λ K jj) (X : PointSpace Λ K) (π : IdealSheaf Λ K) (E : Fin r → Subalgebra Λ K)
    (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K) (x : Fin N → Fin r → K) : Prop :=
  (∀ i, E i ∈ X) ∧ (∀ i i', E i = E i' → i = i') ∧ (∀ i, 1 ≤ α i) ∧ (∀ a, IsLocalEquationChart G X π E α (B a) (x a)) ∧
  ∀ R ∈ X, ∃ a, R ∈ spec (B a)
end

variable (Λ : Type u) [CommRing Λ]

def ExistsBoundaryDivisorData [IsNoetherianRing Λ] : Prop := ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj : ℕ)
  (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁), IsNormalAffineChart A₁ → F₁.X = spec A₁ →
  (∀ R ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R) →
  ∃ (r N : ℕ) (E : Fin r → Subalgebra Λ K₁) (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁),
    IsBoundaryDivisorData F₁.G F₁.X (pullback F₁.X F₁.π) E α B x

def LaurentChartProperties [IsNoetherianRing Λ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] [FaithfulSMul Λ K'] (r : ℕ)
  (z : Fin r → K') (B : Subalgebra Λ K), AlgebraicIndependent K z → IntermediateField.adjoin K (Set.range z) = ⊤ →
  IsNormalAffineChart B →
  IsNormalAffineChart (laurentChart B z) ∧ (∀ R' ∈ spec (laurentChart B z), comapBase R' ∈ spec B) ∧
  (∀ R ∈ spec B, ∃ R' ∈ spec (laurentChart B z), comapBase R' = R) ∧
  ∀ J : IdealSheaf Λ K, (∀ R ∈ spec B, IsStrictNormalCrossingsPrincipal J R) → ∀ R' ∈ spec (laurentChart B z), IsStrictNormalCrossingsPrincipal (pullToExtension (spec B) J) R'

def TorusTorsorIsAffine [IsNoetherianRing Λ] : Prop := ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁]
  (K₂ : Type u) [Field K₂] [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₂]
  (jj r N : ℕ) (G : TorusGrading Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (π : IdealSheaf Λ K₁) (E : Fin r → Subalgebra Λ K₁)
  (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂),
  IsNormalAffineChart A₁ → IsBoundaryDivisorData G (spec A₁) π E α B x → AlgebraicIndependent K₁ lam →
  IntermediateField.adjoin K₁ (Set.range lam) = ⊤ →
  ∃ AA₀ : Subalgebra Λ K₂, IsNormalAffineChart AA₀ ∧ spec AA₀ = (⋃ a, spec (laurentChart (B a) (torusFiberCoords (x a) lam))) ∧
    ∀ (B' : Subalgebra Λ K₁) (x' : Fin r → K₁), IsLocalEquationChart G (spec A₁) π E α B' x' →
      spec (laurentChart B' (torusFiberCoords x' lam)) = {R | R ∈ spec AA₀ ∧ ∀ b ∈ B', algebraMap K₁ K₂ b ∈ R}

def TorusCoordsSpanDistinctPrimes [IsNoetherianRing Λ] : Prop := ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁]
  (K₂ : Type u) [Field K₂] [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₂]
  (jj r N : ℕ) (G : TorusGrading Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (π : IdealSheaf Λ K₁) (E : Fin r → Subalgebra Λ K₁)
  (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂) (AA₀ : Subalgebra Λ K₂),
  IsNormalAffineChart A₁ → IsBoundaryDivisorData G (spec A₁) π E α B x → AlgebraicIndependent K₁ lam →
  IntermediateField.adjoin K₁ (Set.range lam) = ⊤ → IsNormalAffineChart AA₀ →
  spec AA₀ = (⋃ a, spec (laurentChart (B a) (torusFiberCoords (x a) lam))) → ∀ hl : ∀ i, lam i ∈ AA₀,
  (∀ i, (Ideal.span {(⟨lam i, hl i⟩ : AA₀)}).IsPrime) ∧
  ∀ i i', Ideal.span {(⟨lam i, hl i⟩ : AA₀)} = Ideal.span {(⟨lam i', hl i'⟩ : AA₀)} → i = i'

def GradingExtendsToTorusTorsor : Prop := ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj : ℕ) (G : TorusGrading Λ K₁ jj)
  (K₂ : Type u) [Field K₂] [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] (r : ℕ) (lam : Fin r → K₂),
  AlgebraicIndependent K₁ lam → IntermediateField.adjoin K₁ (Set.range lam) = ⊤ →
  ∃ G₂ : TorusGrading Λ K₂ (jj + r), (∀ (l : Fin jj → ℤ) (f : K₁), f ∈ G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj r l)) ∧
    ∀ i, lam i ∈ G₂.pc (torusWeight jj r i)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
