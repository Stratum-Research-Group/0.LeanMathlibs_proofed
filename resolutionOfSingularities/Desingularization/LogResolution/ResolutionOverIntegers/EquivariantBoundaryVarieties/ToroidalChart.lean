import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def unitMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def IsToric {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧ AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤

def IsInterior {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (α : Fin r → ℤ) : Prop :=
  α ∈ Q ∧ ∀ a ∈ Q, ∃ n : ℕ, n • α - a ∈ Q

def IsSharp {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : Prop := ∀ a ∈ Q, -a ∈ Q → a = 0

def IsMonoidIdeal {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (E : Set (Fin r → ℤ)) : Prop :=
  E ⊆ Q ∧ ∀ a ∈ E, ∀ b ∈ Q, a + b ∈ E

def monomialSpanOfSet (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (E : Set (Fin r → ℤ)) : Set K :=
  spanIn R {f | ∃ q ∈ E, f = unitMonomial e q}

def nonunitMonomialIdeal (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  spanIn R {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn R}
end

abbrev ToricPolynomialRing (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) : Type u :=
  MvPolynomial (Fin c) (AddMonoidAlgebra k Q)

noncomputable def toricMonomial (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (q : Q) :
    ToricPolynomialRing k Q c :=
  MvPolynomial.C (AddMonoidAlgebra.single q 1)

noncomputable def toricConst (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (a : k) :
    ToricPolynomialRing k Q c :=
  MvPolynomial.C (AddMonoidAlgebra.single 0 a)

structure ToroidalChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] (p : ℕ) (A : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) where
  toric : IsToric Q
  αint : IsInterior Q α
  c : ℕ
  y : Fin c → K
  S : Type u
  [instCommRing : CommRing S]
  [instAlgebra : Algebra (ToricPolynomialRing k Q c) S]
  [etale : Algebra.Etale (ToricPolynomialRing k Q c) S]
  σ : S →+* K
  G : S
  range : Set.range σ = (A : Set K)
  σconst : ∀ a : k, σ (algebraMap (ToricPolynomialRing k Q c) S (toricConst k Q c a)) = algebraMap k K a
  σmono : ∀ q : Q, σ (algebraMap (ToricPolynomialRing k Q c) S (toricMonomial k Q c q)) = unitMonomial e (q : Fin r → ℤ)
  σy : ∀ i, σ (algebraMap (ToricPolynomialRing k Q c) S (MvPolynomial.X i)) = y i
  ker : RingHom.ker σ = Ideal.span {(p : S) - G}
  Gint : G ∈ Ideal.span {s : S | ∃ q : Q, IsInterior Q (q : Fin r → ℤ) ∧ s = algebraMap (ToricPolynomialRing k Q c) S (toricMonomial k Q c q)}

attribute [instance] ToroidalChart.instCommRing ToroidalChart.instAlgebra ToroidalChart.etale

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsMonomialAntichain (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (s : Finset (Fin r → ℤ)) : Prop :=
  ∀ q ∈ s, ∀ q' ∈ s, unitMonomial e q' / unitMonomial e q ∈ R → q = q'

def IsReducedMonomialExpansion (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (s : Finset (Fin r → ℤ))
    (h : (Fin r → ℤ) → K) : Prop :=
  (↑s ⊆ (Q : Set (Fin r → ℤ))) ∧ IsMonomialAntichain R e s ∧ ∀ q ∈ s, h q ∈ R ∧ h q ∉ nonunitMonomialIdeal R e Q
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
