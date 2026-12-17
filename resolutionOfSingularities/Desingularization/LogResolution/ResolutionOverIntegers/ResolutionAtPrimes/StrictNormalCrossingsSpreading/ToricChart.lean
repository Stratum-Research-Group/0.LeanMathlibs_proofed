import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.LogChartAlgebra.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure ToricChartWithDivisors (p : ℕ) (A : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (α β : Fin r → ℤ) where
  toric : IsToric Q
  αmem : α ∈ Q
  βint : IsInterior Q β
  c : ℕ
  y : Fin c → K
  S : Type u
  [instCommRingEtaleAlgebra : CommRing S]
  [instAlgebraEtaleAlgebra : Algebra (ToricPolynomialRing k Q c) S]
  [etale : Algebra.Etale (ToricPolynomialRing k Q c) S]
  σ : S →+* K
  G : S
  range : Set.range σ = (A : Set K)
  σconst : ∀ a : k, σ (algebraMap (ToricPolynomialRing k Q c) S (toricConst k Q c a)) = algebraMap k K a
  σmono : ∀ q : Q, σ (algebraMap (ToricPolynomialRing k Q c) S (toricMonomial k Q c q)) = unitMonomial e (q : Fin r → ℤ)
  σy : ∀ i, σ (algebraMap (ToricPolynomialRing k Q c) S (MvPolynomial.X i)) = y i
  ker : RingHom.ker σ = Ideal.span {(p : S) - G}
  Gα : ∃ g : S, G = algebraMap (ToricPolynomialRing k Q c) S (toricMonomial k Q c ⟨α, αmem⟩) * g

attribute [instance] ToricChartWithDivisors.instCommRingEtaleAlgebra ToricChartWithDivisors.instAlgebraEtaleAlgebra ToricChartWithDivisors.etale

def IsBoundaryCompatibleChart (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (A : Subalgebra k K) {r : ℕ}
    (e : Fin r → Kˣ) (α β : Fin r → ℤ) : Prop :=
  ∀ R' ∈ spec A, π R' = spanIn R' {unitMonomial e α} ∧ radicalIn R' (boundaryIdealWithDivisors π D R') = radicalIn R' {unitMonomial e β}

def IsFreeModuloUnits (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) {n : ℕ}
    (t : Fin n → Fin r → ℤ) : Prop :=
  (∀ i, t i ∈ Q) ∧ (∀ i, unitMonomial e (t i) ∈ nonUnitsIn R) ∧
  (∀ a ∈ Q, ∃ b : Fin r → ℤ, IsUnitIn R (unitMonomial e b) ∧ ∃ c : Fin n → ℕ, a = b + ∑ i, c i • t i) ∧
  (∀ c c' : Fin n → ℕ, ∀ b b' : Fin r → ℤ, IsUnitIn R (unitMonomial e b) → IsUnitIn R (unitMonomial e b') →
    b + ∑ i, c i • t i = b' + ∑ i, c' i • t i → c = c')

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
