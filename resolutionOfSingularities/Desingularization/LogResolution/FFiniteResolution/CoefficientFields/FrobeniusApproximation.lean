import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def PDegreeLeOfDense : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (M F : Subfield Ω), M ≤ F → IsClosedForValuation w (F : Set Ω) → ThickLocalUniformization.InValuationClosure w (F : Set Ω) (M : Set Ω) →
    ∀ m : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p M m → ∃ m' ≤ m, PBasisAndFrobeniusFiniteness.HasPDegree p F m'

def PDegreeEqAndTranscendentalOfDense : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (l F : Subfield Ω) (U : Ω) (n m : ℕ), l ≤ F → U ∈ F → IsClosedForValuation w (F : Set Ω) →
    ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((l : Set Ω) ∪ {U}) : Set Ω) →
    PBasisAndFrobeniusFiniteness.HasPDegree p F n → PBasisAndFrobeniusFiniteness.HasPDegree p l m → m + 1 ≤ n →
    m + 1 = n ∧ ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ l, w (P.coeff i - c) < ε) → P.eval U ≠ 0

def ThickOfDenseAdjoin : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (l F : Subfield Ω) (U : Ω) (n m : ℕ), l ≤ F → U ∈ F → IsClosedForValuation w (F : Set Ω) →
    ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((l : Set Ω) ∪ {U}) : Set Ω) →
    PBasisAndFrobeniusFiniteness.HasPDegree p F n → PBasisAndFrobeniusFiniteness.HasPDegree p l m → m + 1 = n →
    ThickLocalUniformization.IsThick p (w.comap l.subtype) ∧ ThickLocalUniformization.IsThick p (w.comap (Subfield.closure ((l : Set Ω) ∪ {U})).subtype)

def HasseOperatorBound : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0), ThickLocalUniformization.IsThick p v →
    ∀ (n : ℕ) (τ : Fin n → K), PBasisAndFrobeniusFiniteness.IsPBasis p τ → (∀ i, v (τ i) ≤ 1) →
    ∀ T : K →+* MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) →
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) →
      ∃ r₀ : ℝ≥0, 0 < r₀ ∧ ∀ (h : K) (I : Fin n →₀ ℕ), v (MvPowerSeries.coeff I (T h)) * r₀ ^ I.degree ≤ v h

def ExistsFrobeniusApproxOfStableDisc : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (E : Subfield Ω) (T : Ω) (ρ : ℝ≥0),
    0 < infDist w T E → ρ < infDist w T E →
    (∀ τ : Ω, IsIntegral E τ → w (τ - T) ≤ ρ → ∀ τ' : Ω, aeval τ' (minpoly E τ) = 0 → w (τ' - T) ≤ ρ) →
    ∀ τ : Ω, IsIntegral E τ → w (τ - T) ≤ ρ →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧ ∃ a ∈ E, w (T ^ p ^ j - a) < infDist w T E ^ p ^ j

def InseparableRootFreeAndDerivBound : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (E : Subfield Ω) (z : Ω), z ^ p ∈ E → z ∉ E → 0 < infDist w z E →
    (∀ P : Polynomial Ω, P ≠ 0 → P.natDegree < p → (∀ i, P.coeff i ∈ E) → ∀ τ, P.eval τ = 0 → infDist w z E ≤ w (z - τ)) ∧
    ∀ c : Fin p → Ω, (∀ j, c j ∈ E) →
      w (∑ j : Fin p, ((j : ℕ) : Ω) * c j * z ^ ((j : ℕ) - 1)) * infDist w z E ≤ w (∑ j : Fin p, c j * z ^ (j : ℕ))

def DistToPthPowersLeSupDerivation : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (m : ℕ) (t : Fin m → K) (isLog : Fin m → Bool),
    PBasisAndFrobeniusFiniteness.IsPBasis p t → (∀ i, isLog i = true → v (t i) < 1 ∧ t i ≠ 0) → (∀ i, v (t i) ≤ 1) →
    ∀ d : Fin m → Derivation ℤ K K,
      (∀ i j, d i (t j) = if i = j then (if isLog j = true then t j else 1) else 0) →
      ∀ a : K, (⨅ b : K, v (a - b ^ p)) ≤ Finset.univ.sup (fun i => v (d i a))

def DivMonomialMemClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) {n : ℕ} (τ : Fin n → Ω) (d : RegularLocalChartData p w κ τ) (A : Subring Ω),
      (A : Set Ω) ⊆ adicCompletion w d.R.toSubring →
      ∀ f g : Ω, f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
        g ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g → f / g ∈ adicCompletion w d.R.toSubring →
        f / g ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

def NoRootInOpenDiscOfMinimalFrobenius : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (E : Subfield Ω) (T : Ω) (ρs : ℝ≥0) (j : ℕ), 0 < infDist w T E → ρs < infDist w T E →
    (∀ ρ : ℝ≥0, ρs ≤ ρ → ρ < infDist w T E →
      (∃ τ : Ω, IsIntegral E τ ∧ w (τ - T) ≤ ρ) ∧
      ∀ τ : Ω, IsIntegral E τ → w (τ - T) ≤ ρ → ∀ τ' : Ω, aeval τ' (minpoly E τ) = 0 → w (τ' - T) ≤ ρ) →
    (∃ a ∈ E, w (T ^ p ^ j - a) < infDist w T E ^ p ^ j) →
    (∀ i < j, ∀ a ∈ E, infDist w T E ^ p ^ i ≤ w (T ^ p ^ i - a)) →
    ∀ P : Polynomial Ω, P ≠ 0 → P.natDegree < p ^ j → (∀ i, P.coeff i ∈ E) → ∀ τ, P.eval τ = 0 →
      infDist w T E ≤ w (T - τ)

def DistToPthPowersOfMinimalFrobenius : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (E : Subfield Ω) (T a : Ω) (j : ℕ), 1 ≤ j → a ∈ E →
    w (T ^ p ^ j - a) < infDist w T E ^ p ^ j →
    (∀ i < j, ∀ c ∈ E, infDist w T E ^ p ^ i ≤ w (T ^ p ^ i - c)) →
    ∀ b ∈ E, infDist w T E ^ p ^ j ≤ w (a - b ^ p)

def ExistsSubringClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) {n : ℕ} (τ : Fin n → Ω) (d : RegularLocalChartData p w κ τ) (A : Subring Ω),
      (A : Set Ω) ⊆ adicCompletion w d.R.toSubring →
      ∃ D : Subring Ω, (D : Set Ω) = monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ∧ A ≤ D

def ClosureIsAdicallyClosed : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) {n : ℕ} (τ : Fin n → Ω) (d : RegularLocalChartData p w κ τ) (A : Subring Ω),
      (A : Set Ω) ⊆ adicCompletion w d.R.toSubring →
      ∀ (f : Ω) (g : ℕ → Ω), f ∈ adicCompletion w d.R.toSubring →
        (∀ j, g j ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
        (∀ j, (f - g j) / (∏ i, ((d.x i : d.R) : Ω)) ^ j ∈ adicCompletion w d.R.toSubring) →
        f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

def ExistsRefinementMonomialCompletion : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) →
    ∀ (B S : Subalgebra κ l) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → S), Desingularization.IsValuationChart (Desingularization.restrict w l) S x → B.FG →
      B ≤ S → Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w l) B S x →
      ∀ (a : ℕ) (g : Fin a → Ω), (∀ i, g i ≠ 0 ∧ g i ∈ adicCompletion w (S.map l.val).toSubring) →
      ∃ (S' : Subalgebra κ l) (x' : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → S'), Desingularization.IsValuationChart (Desingularization.restrict w l) S' x' ∧ S ≤ S' ∧
        Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w l) B S' x' ∧
        ∀ i, IsMonomialInCompletion w (S'.map l.val).toSubring (fun j => ((x' j : l) : Ω)) (g i)

def ExistsOrthogonalPBasis : Prop :=
  ∀ (H : Type u) [Field H] [CharP H p] (v : Valuation H ℝ≥0), ThickLocalUniformization.IsThick p v → (∃ n : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p H n) →
    ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (τ : Fin n → H), ThickLocalUniformization.IsPBasis p τ ∧
      ∀ g : H, ∃ a : (Fin n → Fin p) → H, g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p ∧
        ∀ I, v ((∏ i, τ i ^ (I i : ℕ)) * a I ^ p) ≤ c * v g

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
