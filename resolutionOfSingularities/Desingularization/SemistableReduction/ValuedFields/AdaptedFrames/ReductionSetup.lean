import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ReductionSetting
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormalizedPreArc
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {P : Type u} [NormedField P]

def IsGoodReduction (K' : Subfield P) (C : Subring P) (x : C →+* P) : Prop :=
  (∀ y : C, ‖x y‖ ≤ ‖(y : P)‖) ∧
    ∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ K' → ‖x y - y‖ ≤ c * ‖(y : P)‖

def AffineChart (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) : Prop :=
  (∀ ν, a ν ∈ C ∧ ‖a ν‖ ≤ 1) ∧ IsClosed (C : Set P) ∧ K'.toSubring ≤ C ∧
  ∀ y ∈ C, ∃ c : MvPowerSeries (Fin r) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c ∧ (∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    evalAt a c = y

structure IsGaussValuation (K' : Subfield P) (C : Subring P) (D : ℕ → C → C) : Prop where
  le : ∀ m (x : C), ‖(x : P)‖ ≤ 1 → ‖(D m x : P)‖ ≤ 1 ∧ (‖(x : P)‖ < 1 → ‖(D m x : P)‖ < 1)
  zero : ∀ x, D 0 x = x
  fin : ∀ x : C, ‖(x : P)‖ ≤ 1 → ∃ M, ∀ m, M < m → ‖(D m x : P)‖ < 1
  add : ∀ m (x y : C), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 → ‖((D m (x + y) - D m x - D m y : C) : P)‖ < 1
  mul : ∀ m (x y : C), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((D m (x * y) - ∑ i ∈ Finset.range (m + 1), D i x * D (m - i) y : C) : P)‖ < 1
  iter : ∀ l m (x : C), ‖(x : P)‖ ≤ 1 →
    ‖((D l (D m x) - ((l + m).choose l : C) * D (l + m) x : C) : P)‖ < 1
  base : ∀ m (x : C), 0 < m → (x : P) ∈ K' → ‖(x : P)‖ ≤ 1 → ‖(D m x : P)‖ < 1
  ne : ∃ (m : ℕ) (x : C), 0 < m ∧ ‖(x : P)‖ ≤ 1 ∧ ‖(D m x : P)‖ = 1

def residueAt {C : Subring P} (D : ℕ → C → C) (t : P) (x : C →+* P) : Prop :=
  ∀ y : C, ‖(y : P)‖ ≤ 1 → ∃ M₀, ∀ M, M₀ ≤ M →
    ‖x y - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m‖ < 1

def IsRingOrthogonalBasis (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) : Prop :=
  (∀ i, z i ∈ A ∧ ‖z i‖ ≤ 1) ∧
  (∀ y ∈ A, ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * c I ^ p) ∧
  ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) → ∀ J, ‖c J‖ ^ p ≤ ‖∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * c I ^ p‖

def RadiusLe (N : Subfield P) (c : ℝ) (f : PowerSeries P) : Prop :=
  (∀ m, PowerSeries.coeff m f ∈ N ∧ ‖PowerSeries.coeff m f‖ ≤ c) ∧
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m f‖) Filter.atTop (nhds 0)

def scalar (p : ℕ) (P₀ : Subfield P) : Prop :=
  (∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) ∧ ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r

def IsLift (K' N : Subfield P) (C : Subring P) (D : ℕ → C → C) (φ : C →+* PowerSeries P) : Prop :=
  (∀ y : C, RadiusLe N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
  (∀ y : C, ‖(y : P)‖ ≤ 1 → ∀ m, ‖PowerSeries.coeff m (φ y) - D m y‖ < 1) ∧
  ∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ K' → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖
end

def IsNonneg {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] (η : K →ₐ[k] P)
    (Kb : Set P) (C : Subring P) : Prop :=
  ∀ φ : C →+* PowerSeries P, (∀ y : C, RadiusLe ⊤ ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) →
    (∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ Kb → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) →
    (∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ Set.range η → ∀ m, 0 < m →
      ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) →
    ∀ y : C, ‖(y : P)‖ ≤ 1 → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ < 1

def IsLargeBound (k : Type u) [Field k] {P : Type u} [NormedField P] [Algebra k P] (N : Set P) : Prop :=
  ∀ S : Set P, Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0 → IsLargeOver (k := k) S ∧
    ∃ z : P, ‖z‖ = 1 ∧ ∀ G : Polynomial P, (∀ i, G.coeff i ∈ IntermediateField.adjoin k S) →
      ∀ i, ‖G.coeff i‖ ≤ ‖G.eval z‖

structure ReductionSetup (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    [Fact p.Prime] where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  [chp : CharP P p]
  big : LargeAction k P
  η : K →ₐ[k] P
  iso : ∀ g, ‖η g‖ = v g
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  comparisonConstant : Subring P
  scal : scalar p P₀
  P₀_k : ∀ c : k, algebraMap k P c ∈ P₀
  le₁ : P₀ ≤ K'
  le₂ : comparisonConstant ≤ N.toSubring
  hL : ∀ g, η g ∈ comparisonConstant
  closedN : IsClosed (N : Set P)
  closedK : IsClosed (K' : Set P)
  tens : ∀ D, TensorIso (power p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (power p D N)
  j : ℕ
  u : Fin j → K'
  opb : IsOrthogonalBasis p u
  bigN : IsLargeBound k (N : Set P)
  small : SmallSet (N : Set P)
  univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) → (∀ g, ‖x g‖ = ‖(g : P)‖) →
    (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z
  r : ℕ
  gen : Fin r → P
  aff : AffineChart K' comparisonConstant gen
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e
  D : ℕ → comparisonConstant → comparisonConstant
  ga : IsGaussValuation K' comparisonConstant D
  lam : P
  lam_mem : lam ∈ P₀ ∧ lam ≠ 0
  act : ∀ h : P ≃ₐ[k] P, IsIsoOver (η.fieldRange : Set P) h → ∀ t : P, ‖t‖ ≤ 1 →
    ∀ x : comparisonConstant →+* P, IsGoodReduction K' comparisonConstant x → residueAt D t x → ∃ x' : comparisonConstant →+* P, IsGoodReduction K' comparisonConstant x' ∧
      (∀ g, x' ⟨η g, hL g⟩ = h (x ⟨η g, hL g⟩)) ∧ residueAt D (h (lam * t) / lam) x'
  nn : IsNonneg η (K' : Set P) comparisonConstant

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def teichmuller : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ N : Subfield P)
    (A : Subring P) (s : ℕ) (z : Fin s → P) (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (ε : ℝ),
    scalar p P₀ → P₀.toSubring ≤ A → A ≤ N.toSubring → IsClosed (N : Set P) → IsRingOrthogonalBasis p A z → ε < 1 → 0 ≤ ε →
    (∀ y ∈ A, ‖y‖ ≤ 1 → RadiusLe N 1 (φ₁ y) ∧ ‖PowerSeries.coeff 0 (φ₁ y) - y‖ ≤ ε) →
    (∀ y ∈ A, ∀ y' ∈ A, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      RadiusLe N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ RadiusLe N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) →
    (∀ c ∈ P₀, ‖c‖ ≤ 1 → RadiusLe N ε (φ₁ c - PowerSeries.C c)) →
    (∀ i, RadiusLe N 1 (zs i) ∧ PowerSeries.coeff 0 (zs i) = z i ∧ RadiusLe N ε (φ₁ (z i) - zs i)) →
    ∃ φ : A →+* PowerSeries P, (∀ y : A, RadiusLe N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
      ∀ y : A, ‖(y : P)‖ ≤ 1 → RadiusLe N ε (φ y - φ₁ y)

def phi : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (K' N : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (D : ℕ → C → C), IsClosed (K' : Set P) → IsClosed (N : Set P) →
    (∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ) → C ≤ N.toSubring → AffineChart K' C a → IsGaussValuation K' C D →
    ∃ (φ₁ : P → PowerSeries P) (ε : ℝ), ε < 1 ∧ 0 ≤ ε ∧
      (∀ y : C, ‖(y : P)‖ ≤ 1 → RadiusLe N 1 (φ₁ y) ∧ PowerSeries.coeff 0 (φ₁ y) = y ∧
        ∀ m, ‖PowerSeries.coeff m (φ₁ y) - D m y‖ < 1) ∧
      (∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
        RadiusLe N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ RadiusLe N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) ∧
      ∀ c ∈ K', ‖c‖ ≤ 1 → RadiusLe N ε (φ₁ c - PowerSeries.C c)

def IsGaussOrthogonalBasis : Prop :=
  ∀ (κ R : Type u) [Field κ] [CharP κ p] [CommRing R] [IsDomain R] [Algebra κ R] [Algebra.FiniteType κ R]
    (j : ℕ) (u : Fin j → κ), (∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I * c I ^ p) →
    ∀ γ : R →ₐ[κ] Polynomial R, (∀ g, (γ g).coeff 0 = g) →
    (∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m)) →
    ∃ (f : R) (s : ℕ) (z : Fin s → R), f ≠ 0 ∧ γ f = Polynomial.C f ∧
      (∀ c : (Fin s → Fin p) → R, ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p = 0 → c = 0) ∧
      ∀ y : R, ∃ (e : ℕ) (c : (Fin s → Fin p) → R),
        f ^ (p * e) * y = ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p

def IsLocalOrthogonalBasis : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ K' : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K') (D : ℕ → C → C),
    scalar p P₀ → P₀ ≤ K' → IsClosed (K' : Set P) → IsOrthogonalBasis p u → AffineChart K' C a → IsGaussValuation K' C D →
    ∃ (f : C) (A : Subring P) (s : ℕ) (z : Fin s → P), ‖(f : P)‖ = 1 ∧ (∀ m, 0 < m → ‖(D m f : P)‖ < 1) ∧
      (A : Set P) = closure {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} ∧ (∀ i, z i ∈ C) ∧ IsRingOrthogonalBasis p A z

def ExistsLift : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ K' N : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K') (D : ℕ → C → C),
    scalar p P₀ → P₀ ≤ K' → IsClosed (K' : Set P) → IsClosed (N : Set P) → C ≤ N.toSubring → IsOrthogonalBasis p u →
    AffineChart K' C a → IsGaussValuation K' C D → ∃ φ : C →+* PowerSeries P, IsLift K' N C D φ

def ExistsSemistableReduction : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    Nonempty (ReductionSetup k K v p) → IsNormalizedPreArc k p v

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
