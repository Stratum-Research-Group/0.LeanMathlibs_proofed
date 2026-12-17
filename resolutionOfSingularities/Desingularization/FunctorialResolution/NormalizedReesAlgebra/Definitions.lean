import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (N : Submodule A K) (x : K) : Prop :=
  ∃ (n : ℕ) (a : ℕ → K), (∀ i, a i ∈ N ^ i) ∧
    x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), a (i + 1) * x ^ (n - i) = 0

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (I : Ideal A) : Submodule A K := Submodule.map (Algebra.linearMap A K) I

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) : Prop :=
  Q.baseIdeal = IS ∧ ∀ ν : ℕ × ℕ, (Q.piece ν : Set K) = {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2) x}

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField (A : Type u) [CommRing A] (r : ℕ) : Type u := FractionRing (MvPolynomial (Fin r) A)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable {A : Type u} [CommRing A] {r : ℕ} (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.X D)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor {A : Type u} [CommRing A] {r : ℕ} (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) :
    Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d)) + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d)) * Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D} +
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ d * 𝔡) * Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3} + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔡 ^ 2) * Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4}

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule {A : Type u} [CommRing A] {r : ℕ} (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal 𝔠 * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataExistence : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔈 : Submodule A K) (IS : Ideal A),
    ∃ Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataFiniteGeneration : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {r : ℕ} (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS → Q.bigradedAlgebra.FG ∧ ∀ ν, (Q.piece ν).FG

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartBoundaryPrincipal : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A] {r : ℕ} (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ),
    1 ≤ α → 1 ≤ β → ∀ Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS →
    ∀ (n n' : ℕ) (m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Q.chartParameter h₁ h₂ ∈ nonZeroDivisors (Q.Chart h₁ h₂) ∧
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS = Ideal.span {Q.chartParameter h₁ h₂}

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular {C : Type u} [CommRing C] [IsLocalRing C] {A : Type u} [CommRing A] [Algebra A C] {r : ℕ}
    (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  IsRegularLocalRing C ∧ ∃ (a : C) (l : Fin r → C) (m : ℕ) (z : Fin m → C),
    𝔞.map (algebraMap A C) = Ideal.span {a} ∧ (∀ D, (𝔡 D).map (algebraMap A C) = Ideal.span {a ^ d * l D}) ∧
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal C ∧ ringKrullDim C = m ∧
    ∃ σ : {D : Fin r // ¬ IsUnit (l D)} → Fin m, Function.Injective σ ∧ ∀ D, Associated (l D.1) (z (σ D))

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {r : ℕ} (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ), 1 ≤ α → 1 ≤ β → Even d →
    (∀ f ∈ 𝔟, ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime],
      ¬ (IS.map (algebraMap A _) ≤ 𝔓) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d) →
    ∀ Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS →
    ∀ (n n' : ℕ) (m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI : Algebra (Polynomial k) (Localization.Away (Q.chartParameter h₁ h₂)) :=
        ((Polynomial.aeval (algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))
          (Q.chartParameter h₁ h₂))).toRingHom).toAlgebra
      Algebra.Smooth (Polynomial k) (Localization.Away (Q.chartParameter h₁ h₂))

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataSmoothBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [IsReduced A] [Algebra.Smooth A B] {r : ℕ} (𝔠 𝔞 IS : Ideal A)
    (𝔡 : Fin r → Ideal A) (d : ℕ) (φK : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r),
    φK.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map (algebraMap A B)) →
    ∀ (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS →
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔠.map (algebraMap A B)) (𝔞.map (algebraMap A B)) (fun D => (𝔡 D).map (algebraMap A B)) d)
      (IS.map (algebraMap A B)) →
    ∃ Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra,
      ∀ (ν : ℕ × ℕ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hx : x ∈ Q.piece ν) (b : B),
        ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ)) =
          AddMonoidAlgebra.single ν (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b * φK x)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing {C : Type u} [CommRing C] {r : ℕ} (l : Fin r → C) (Sset : Finset (Fin r)) : Type u :=
  MvPolynomial (Fin r ⊕ Fin r) C ⧸ (Ideal.span (Set.range fun D : Fin r =>
    (if D ∈ Sset then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
    else MvPolynomial.X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C)) : Ideal (MvPolynomial (Fin r ⊕ Fin r) C))

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRingRegularity : Prop :=
  ∀ (C : Type u) [CommRing C] [IsLocalRing C] [IsRegularLocalRing C] {r : ℕ} (l : Fin r → C) (m : ℕ)
    (z : Fin m → C), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal C → ringKrullDim C = m →
    (∃ σ : {D : Fin r // ¬ IsUnit (l D)} → Fin m, Function.Injective σ ∧ ∀ D, Associated (l D.1) (z (σ D))) →
    ∀ (Sset : Finset (Fin r)) (P : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset)) [P.IsPrime],
      P.comap (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset)) = IsLocalRing.maximalIdeal C →
      IsRegularLocalRing (Localization.AtPrime P)

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionFieldMapExistence : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] (r : ℕ),
    ∃ φK : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r, φK.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map (algebraMap A B))

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataMonomialDecomposition : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {r : ℕ} (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS → ∀ (ν : ℕ × ℕ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), x ∈ Q.piece ν →
      ∃ (e : A) (p : MvPolynomial (Fin r) A), e ∈ nonZeroDivisors A ∧
        algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C e) * x = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p ∧
        ∀ a ∈ p.support, ∃ y ∈ Q.piece ν,
          algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C e) * y =
            algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.monomial a (p.coeff a))

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
