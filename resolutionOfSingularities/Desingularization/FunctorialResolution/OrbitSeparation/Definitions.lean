import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

abbrev GroupUnitVariables (r : ℕ) : Type := (Fin r × Fin r) ⊕ (Fin r × Fin r) ⊕ Fin 2

def evaluateRepresentation {k : Type u} [Field k] {r n : ℕ} (ρ : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
    {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u : Dˣ) : Matrix (Fin n) (Fin n) D :=
  ρ.map (MvPolynomial.aeval (Sum.elim (fun ij => (g₀ : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
    (Sum.elim (fun ij => ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
      (fun i : Fin 2 => if i = 0 then (u : D) else ((u⁻¹ : Dˣ) : D)))))

def IsDiagonalPreservingRepresentation {k : Type u} [Field k] {r n : ℕ} (ρ : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k)) : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra k D],
    evaluateRepresentation ρ (1 : GL (Fin r) D) 1 = 1 ∧
    (∀ (g₀ g₁ : GL (Fin r) D) (u u' : Dˣ), evaluateRepresentation ρ (g₀ * g₁) (u * u') = evaluateRepresentation ρ g₀ u * evaluateRepresentation ρ g₁ u') ∧
    (∀ (g₀ : GL (Fin r) D) (u : Dˣ), (g₀ : Matrix (Fin r) (Fin r) D).IsDiag → (evaluateRepresentation ρ g₀ u).IsDiag)

def evaluateTwisted {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r n dl : ℕ}
    (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) (N : ℕ) {D : Type u} [CommRing D]
    [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) : Matrix (Fin n) (Fin dl) D :=
  ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) ^ N) •
    Kmat.map (MvPolynomial.eval₂ σ.toRingHom (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2))

def columnSpan {D : Type u} [CommRing D] {n dl : ℕ} (K : Matrix (Fin n) (Fin dl) D) : Submodule D (Fin n → D) :=
  LinearMap.range K.mulVecLin

def IsStableUnderWeightConjugation (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (e' : Fin r → ℕ)
    (I : Ideal (FrameGroupoidRing k R r)) : Prop :=
  ∀ (D : Type u) [CommRing D] (u : Dˣ) (x y : FrameGroupoidRing k R r →+* D), IsPointOf (separablePart k R r I) x →
    pointSource y = pointSource x → pointTarget y = pointTarget x →
    pointMatrix y = Matrix.diagonal (fun i => (u : D) ^ e' i) * pointMatrix x * Matrix.diagonal (fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) →
    IsPointOf (separablePart k R r I) y

def ExistsOrbitSeparatingFamily : Prop :=
  ∀ (k R : Type u) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.Smooth k R] (r : ℕ) (e e' : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R),
    f₀ ≠ 0 → (sourceAway k R r I f₀).Smooth → (targetAway k R r I f₀).Smooth → IsSubgroupoidAway k R r f₀ (separablePart k R r I) →
    ContainsWeightedTorus k R r e (separablePart k R r I) → IsStableUnderWeightConjugation k R r e' I →
    ∃ (a : R) (n dl N : ℕ) (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
      (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)),
      a ≠ 0 ∧ f₀ ∣ a ∧ IsDiagonalPreservingRepresentation ρW ∧
      (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D), IsUnit (σ a) →
        ∃ Linv : Matrix (Fin dl) (Fin n) D, Linv * evaluateTwisted Kmat N σ g = 1) ∧
      (∀ (D : Type u) [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D),
        IsUnit (σ a) → IsUnit (σ' a) →
        (columnSpan (evaluateTwisted Kmat N σ g) = columnSpan (evaluateTwisted Kmat N σ' g') ↔
          ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
            pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D))) ∧
      (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ a) →
        columnSpan (evaluateTwisted Kmat N σ (g * g₀⁻¹)) = (columnSpan (evaluateTwisted Kmat N σ g)).map (evaluateRepresentation ρW g₀ 1).mulVecLin) ∧
      (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g' : GL (Fin r) D) (u : Dˣ), IsUnit (σ a) →
        (g' : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (u : D) ^ e' i) * g →
        columnSpan (evaluateTwisted Kmat N σ g') = (columnSpan (evaluateTwisted Kmat N σ g)).map (evaluateRepresentation ρW 1 u).mulVecLin)

end

end Desingularization.FunctorialResolution.OrbitSeparation
