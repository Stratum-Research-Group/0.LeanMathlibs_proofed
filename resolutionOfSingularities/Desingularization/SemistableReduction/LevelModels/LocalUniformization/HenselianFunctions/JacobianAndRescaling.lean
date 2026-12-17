import Mathlib

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

noncomputable def jacobian {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}
    (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → C) : Matrix (Fin m) (Fin m) C :=
  fun i j => aeval y (pderiv j (G i))

def IsSimpleSolution {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}
    (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → C) : Prop :=
  (∀ i, aeval y (G i) = 0) ∧ IsUnit (jacobian G y).det

def HenselLiftUnique : Prop := ∀ (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (I : Ideal C) (m : ℕ)
  (G : Fin m → MvPolynomial (Fin m) A) (y y' : Fin m → C), I ≤ Ideal.jacobson ⊥ →
  IsSimpleSolution G y → (∀ i, aeval y' (G i) = 0) → (∀ i, y' i - y i ∈ I) → y' = y

def HenselLemmaForSystems : Prop := ∀ (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (I : Ideal C)
  [IsAdicComplete I C] (m : ℕ) (G : Fin m → MvPolynomial (Fin m) A) (y₀ : Fin m → C),
  (∀ i, aeval y₀ (G i) ∈ I) → IsUnit (jacobian G y₀).det → ∃ y, IsSimpleSolution G y ∧ ∀ i, y i - y₀ i ∈ I

def HasSmallCoeffs {K : Type*} [Field K] (v : Valuation K ℝ≥0) {σ : Type*} (p : MvPolynomial σ v.integer) : Prop :=
  ∀ d, v ((p.coeff d : v.integer) : K) < 1

noncomputable def scaleVars {V σ : Type*} [CommRing V] (ν : V) : MvPolynomial σ V →ₐ[V] MvPolynomial σ V :=
  aeval fun i => C ν * X i

def HenselSolutionOverconvergent : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (e m : ℕ)
  (G : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) v.integer))
  (y₀ : Fin m → MvPolynomial (Fin e) v.integer) (c : v.integer), IsUnit c →
  (∀ i, HasSmallCoeffs v (aeval y₀ (G i))) → HasSmallCoeffs v ((jacobian G y₀).det - C c) →
  ∀ ϖ : v.integer, ϖ ≠ 0 → v (ϖ : K) < 1 →
  ∃ (y₁ : Fin m → MvPolynomial (Fin e) v.integer) (θ : ℝ≥0), θ < 1 ∧ (∀ i, HasSmallCoeffs v (y₁ i - y₀ i)) ∧
    HasSmallCoeffs v ((jacobian G y₁).det - C c) ∧
    ∀ ν : v.integer, θ < v (ν : K) →
      ∃ H : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) v.integer),
        (∀ i d, HasSmallCoeffs v ((H i - C (C c) * X i).coeff d)) ∧
        ∀ i, ∑ j, C ((jacobian G y₁).adjugate i j) *
            aeval (fun l => C (y₁ l) + C (C ϖ) * X l : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) v.integer)) (G j)
          = C (C ϖ) * MvPolynomial.map (scaleVars ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H i)

def QuotientByMonicPowersFree : Prop := ∀ (T : Type u) [CommRing T] (e q : ℕ) (P : Fin e → MvPolynomial (Fin e) T), 0 < q →
  (∀ i, P i = 0 ∨ (P i).totalDegree < q) →
  Module.Free T (MvPolynomial (Fin e) T ⧸ Ideal.span (Set.range fun i => X i ^ q + P i)) ∧
  Module.Finite T (MvPolynomial (Fin e) T ⧸ Ideal.span (Set.range fun i => X i ^ q + P i))

def CharpolyRootsEqValues : Prop := ∀ (T E F : Type u) [CommRing T] [Nontrivial T] [CommRing E] [Algebra T E] [Module.Free T E]
  [Module.Finite T E] [Field F] [IsAlgClosed F] (π : T →+* F) (g : E) (z : F),
  ((LinearMap.charpoly (Algebra.lmul T E g)).map π).IsRoot z ↔
    ∃ χ : E →+* F, χ.comp (algebraMap T E) = π ∧ χ g = z

def RootBoundIffCoeffBound : Prop := ∀ (F : Type u) [Field F] [IsAlgClosed F] (w : Valuation F ℝ≥0) (p : Polynomial F)
  (θ : ℝ≥0), p.Monic →
  ((∀ z, p.IsRoot z → w z ≤ θ) ↔ ∀ i ≤ p.natDegree, w (p.coeff (p.natDegree - i)) ≤ θ ^ i)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
