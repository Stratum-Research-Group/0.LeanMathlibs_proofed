import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def IsPrimeElementIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (x : K) : Prop :=
  ∀ a b : K, a ∈ R → b ∈ R → a * b ∈ spanIn R {x} → a ∈ spanIn R {x} ∨ b ∈ spanIn R {x}

def ChartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → ToricAdicChart p A Q e α β → ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  (∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • β) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) →
    ∃ q ∈ Q, (∃ (n : ℕ) (f : Fin r → ℤ), f ∈ Q ∧ IsUnitIn R (unitMonomial e f) ∧ n • α + f - q ∈ Q) ∧
      ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) ∧
  (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E}) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))

def ChartBoundaryPointIsGood (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → ToricAdicChart p A Q e α β → IsBoundaryCompatibleChart π D A e α β →
  ∀ R' ∈ spec A, unitMonomial e α ∈ nonUnitsIn R' →
    IsLogRegularWithDivisorsPrincipal π D R' ∧ (∃ C : LogCoordinates R' (boundaryIdealWithDivisors π D R'),
      ∀ a ∈ C.Q, ∃ q ∈ Q, ∃ u, IsUnitIn R' u ∧ unitMonomial C.e a = u * unitMonomial e q) ∧
    (IsSncAt (boundaryIdealWithDivisors π D) R' ↔ ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), IsFreeModuloUnits R' Q e t)

def AdjoinToricMonoidIsChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → ToricAdicChart p A Q e α β →
  (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsRegularLocalRing R) →
  ∀ (Q' : AddSubmonoid (Fin r → ℤ)) (q₀ : Fin r → ℤ), IsToric Q' → Q ≤ Q' → q₀ ∈ Q →
    (∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) → (∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α) →
    ∀ A' : Subalgebra Λ K, A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ normalization A' = A' ∧ Nonempty (ToricAdicChart p A' Q' e α β) ∧
      ∀ R' ∈ spec A', IsUnitIn R' (unitMonomial e α) → IsRegularLocalRing R'

def ChartBoundaryComponentsFacets (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  (∀ ξ ∈ ToricResolution.components V (boundaryIdealWithDivisors π D) R, ∃ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
    (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ (∀ a, ToricResolution.ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧
    ((1 : K) ∉ π ξ ↔ φ α ≠ 0)) ∧
  (∀ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
    ∃ ξ ∈ ToricResolution.components V (boundaryIdealWithDivisors π D) R, ∀ a, ToricResolution.ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), IsFreeModuloUnits u Q e t ∧ IsRegularLocalRing u ∧
      radicalIn u (boundaryIdealWithDivisors π D u) = radicalIn u {unitMonomial e (∑ i, t i)}

def PrimeMonomialsAtUnitLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
  ∀ (n : ℕ) (t : Fin n → Fin r → ℤ) (φ : Fin n → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) →
    (∀ i, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) → (∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0) →
    (∀ i j, φ i (t j) = if i = j then 1 else 0) →
    (∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) →
    (∀ i, IsPrimeElementIn u (unitMonomial e (t i))) ∧ ∀ i i', i ≠ i' → unitMonomial e (t i) ∉ spanIn u {unitMonomial e (t i')}

def ExistsCentredShrunkChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (A R : Subalgebra Λ K) (Sg : Set K),
  ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → Sg.Finite → IsGeneratedOn A π Sg →
  (∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') →
  (1 : K) ∉ π R → IsLogRegularWithDivisorsPrincipal π D R →
  (∀ i, (D i).Finite) → (∀ i, ∀ O ∈ D i, IsDVRSubalgebra O) →
  ∀ C : LogCoordinates R (boundaryIdealWithDivisors π D R), ∃ s ∈ A, IsUnitIn R s ∧ ∃ α β : Fin C.r → ℤ,
    Nonempty (ToricAdicChart p (away A s) C.Q C.e α β) ∧ IsBoundaryCompatibleChart π D (away A s) C.e α β ∧ unitMonomial C.e α ∈ nonUnitsIn R ∧
    IsCentredShrunk R (away A s) C.Q C.e

def MonomialIdealIntegralClosureEq (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  ∀ E, IsMonoidIdeal Q E →
    idealIntegralClosure R (monomialSpanOfSet R e E) = monomialSpanOfSet R e {q | q ∈ Q ∧ ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, 0 ≤ lam a) →
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → lam a = 0) → ∀ b, (∀ a ∈ E, b ≤ lam a) → b ≤ lam q}

def UnitClassSumNotMemNonunitMonomialIdeal (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (A A' : Subalgebra Λ K) {r : ℕ} (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → ToricAdicChart p A Q e α β → ToricAdicChart p A' Q' e α β → Q ≤ Q' →
  A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
  ∀ R ∈ spec A, ∀ R' ∈ spec A', R ≤ R' → unitMonomial e α ∈ nonUnitsIn R' →
  ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
  ∀ (c : Finset (Fin r → ℤ)) (q₀ : Fin r → ℤ), q₀ ∈ s → c ⊆ s → (∀ q ∈ s, q ∈ c ↔ IsUnitIn R' (unitMonomial e (q - q₀))) →
    (∑ q ∈ c, unitMonomial e (q - q₀) * h q) ∉ nonunitMonomialIdeal R' e Q'

def IsProdNatOrthant {r₁ b : ℕ} (Q : AddSubmonoid (Fin (r₁ + b) → ℤ)) (Q₁ : AddSubmonoid (Fin r₁ → ℤ)) : Prop :=
  ∀ q : Fin (r₁ + b) → ℤ, q ∈ Q ↔ (fun i => q (Fin.castAdd b i)) ∈ Q₁ ∧ ∀ j, 0 ≤ q (Fin.natAdd r₁ j)

def ChartAway : Prop :=
  ∀ {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
    ToricAdicChart p A Q e α β → ∀ f ∈ A, f ≠ 0 → Nonempty (ToricAdicChart p (away A f) Q e α β)

def ChartOfProdNatOrthant : Prop :=
  ∀ {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] (A : Subalgebra Λ K) {r₁ b : ℕ}
    (Q : AddSubmonoid (Fin (r₁ + b) → ℤ)) (Q₁ : AddSubmonoid (Fin r₁ → ℤ)) (e : Fin (r₁ + b) → Kˣ) (α₁ β₁ : Fin r₁ → ℤ),
    IsProdNatOrthant Q Q₁ → ToricAdicChart p A Q e (Fin.append α₁ 0) (Fin.append β₁ 1) →
    Nonempty (ToricAdicChart p A Q₁ (fun i => e (Fin.castAdd b i)) α₁ β₁)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
