import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity (boundaryIdealWithDivisors IsBoundaryCompatibleChart IsMonomialAt)

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def StarSubdivisionDictionaryOverZ : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ η ∈ V, (1 : K) ∉ pullback F.X F.π η → IsStratum (boundaryIdealWithDivisors (pullback F.X F.π) D) η →
  ∀ w : components V (boundaryIdealWithDivisors (pullback F.X F.π) D) η → ℚ, (∀ ξ, 0 < w ξ) →
  (∀ m ∈ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) η, ∃ z : ℤ, weightedOrderSum V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w m = z) → 2 ≤ (components V (boundaryIdealWithDivisors (pullback F.X F.π) D) η).ncard →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
    IsCoherentIdeal V (starIdeal V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w N) ∧ (∀ R ∈ V, IsMonomialIdealAt (boundaryIdealWithDivisors (pullback F.X F.π) D) (starIdeal V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w N) R) ∧
    IsCosupportedIn V (starIdeal V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w N) (pullback F.X F.π) ∧
    ∀ R ∈ V, R ≤ η → ∀ R' ∈ normalizedBlowup V (starIdeal V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w N), Dominates R' R →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (boundaryIdealWithDivisors (pullback F.X F.π) D) R' ∧
      (∀ m' ∈ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R', ∃ m₁ ∈ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ m₂ ∈ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (boundaryIdealWithDivisors (pullback F.X F.π) D) ρ ∧
        ¬ (components V (boundaryIdealWithDivisors (pullback F.X F.π) D) η ⊆ components V (boundaryIdealWithDivisors (pullback F.X F.π) D) ρ) ∧
        ∃ (ξ' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (normalizedBlowup V (starIdeal V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w N)) (boundaryIdealWithDivisors (pullback F.X F.π) D) R' = insert ξ' (components V (boundaryIdealWithDivisors (pullback F.X F.π) D) ρ) ∧
          ∀ m ∈ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R, (c : ℚ) * (ord (boundaryIdealWithDivisors (pullback F.X F.π) D) ξ' m : ℚ) = weightedOrderSum V (boundaryIdealWithDivisors (pullback F.X F.π) D) η w m

def PullbackPrincipalAtPoint : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    IsNormalVariety W → ∀ R ∈ W, ∀ R₁ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsChartPoint R₁ → Dominates R₁ R → IsPrincipalAt J R → J R ⊆ R →
      IsPrincipalAt (pullback W J) R₁

def NonSncLiesOverZ : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ R ∈ V, ¬ IsSncAt (boundaryIdealWithDivisors (pullback F.X F.π) D) R → (1 : K) ∉ pullback F.X F.π R

def ExistsCentredChart : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R →
  ∃ (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) ∧
    IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β ∧ unitMonomial e α ∈ nonUnitsIn R ∧ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e

def ClassSumNotMemNonunitMonomialIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (A A' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ} (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A' Q' e α β → Q ≤ Q' →
  A' = Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
  ∀ R ∈ spec A, ∀ R' ∈ spec A', R ≤ R' → unitMonomial e α ∈ nonUnitsIn R' →
  ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
  ∀ (c : Finset (Fin r → ℤ)) (q₀ : Fin r → ℤ), q₀ ∈ s → c ⊆ s → (∀ q ∈ s, q ∈ c ↔ IsUnitIn R' (unitMonomial e (q - q₀))) →
    (∑ q ∈ c, unitMonomial e (q - q₀) * h q) ∉ nonunitMonomialIdeal R' e Q'

def MonomialExpansionPersists : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialAt (pullback F.X F.π) D J R) → IsCosupportedIn V J (pullback F.X F.π) →
  ∀ R ∈ V, ∀ f ∈ R, ∃ T : Set K, T.Finite ∧ T ⊆ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R ∧ f ∈ spanIn R T ∧
    ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ M ⊆ boundaryMonoid (boundaryIdealWithDivisors (pullback F.X F.π) D) R',
      (∃ n : ℕ, ∀ g ∈ pullback F.X F.π R', g ^ n ∈ spanIn R' M) → f ∈ spanIn R' M → T ⊆ spanIn R' M

def IsProdNatOrthant {r₁ b : ℕ} (Q : AddSubmonoid (Fin (r₁ + b) → ℤ)) (Q₁ : AddSubmonoid (Fin r₁ → ℤ)) : Prop :=
  ∀ q : Fin (r₁ + b) → ℤ, q ∈ Q ↔ (fun i => q (Fin.castAdd b i)) ∈ Q₁ ∧ ∀ j, 0 ≤ q (Fin.natAdd r₁ j)

def saturationAdd {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (T : Finset (Fin r → ℤ)) : Set (Fin r → ℤ) :=
  {q | ∃ n : ℕ, 0 < n ∧ ∃ a ∈ Q, ∃ c : (Fin r → ℤ) → ℕ, n • q = a + ∑ t ∈ T, c t • t}

def SaturationAddProdSplit : Prop :=
  ∀ {r₁ b : ℕ} (Q : AddSubmonoid (Fin (r₁ + b) → ℤ)) (Q₁ : AddSubmonoid (Fin r₁ → ℤ)) (T : Finset (Fin (r₁ + b) → ℤ)),
    IsProdNatOrthant Q Q₁ → (∀ t ∈ T, ∀ j, t (Fin.natAdd r₁ j) = 0) →
    ∀ q : Fin (r₁ + b) → ℤ, q ∈ saturationAdd Q T ↔
      (fun i => q (Fin.castAdd b i)) ∈ saturationAdd Q₁ (T.image (fun t i => t (Fin.castAdd b i))) ∧
        ∀ j, 0 ≤ q (Fin.natAdd r₁ j)

def PrincipalCosupportedIsMonomial : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {m : ℕ}
    (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (g : K),
    g ∈ R → g ≠ 0 → J R = spanIn R {g} → π R ⊆ radicalIn R {g} → IsMonomialAt π D J R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
