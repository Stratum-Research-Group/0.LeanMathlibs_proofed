import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

def OrdIsMonoidValuation (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) (ξ : Subalgebra k K), IsChartPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ boundaryMonoid π ξ, ∀ m' ∈ boundaryMonoid π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x

structure StarSubdivisionSetting {k K : Type u} [CommRing k] [Field K] [Algebra k K] (T : EtaleChartStructure k) (πb : IdealSheaf k K) (V : PointSpace k K)
    (η : Subalgebra k K) : Prop where
  var : IsNormalVariety V
  sub : ∀ R : Subalgebra k K, πb R ⊆ R
  span : ∀ R : Subalgebra k K, spanIn R (πb R) = πb R
  idl : IsCoherentIdeal V πb
  good : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular πb R
  fin : ∀ R ∈ V, (components V πb R).Finite
  div : ∀ R ∈ V, ∀ m ∈ boundaryMonoid πb R, ∀ m' ∈ boundaryMonoid πb R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V πb R, ord πb ξ m ≤ ord πb ξ m')
  gen : ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ boundaryMonoid πb R, IsUnitIn R' m ∧ ∀ ξ ∈ components V πb R, (R' ≤ ξ ↔ ord πb ξ m = 0)) ∧
      ∀ m' ∈ boundaryMonoid πb R', ∃ m ∈ boundaryMonoid πb R, IsUnitIn R' (m' / m)
  face : ∀ R ∈ V, ∀ m ∈ boundaryMonoid πb R, ∃ η' ∈ V, R ≤ η' ∧ IsStratum πb η' ∧ IsUnitIn η' m ∧
      ∀ ξ ∈ components V πb R, (η' ≤ ξ ↔ ord πb ξ m = 0)
  uniq : ∀ R ∈ V, ∀ η₁ ∈ V, ∀ η₂ ∈ V, R ≤ η₁ → R ≤ η₂ → IsStratum πb η₁ → IsStratum πb η₂ →
      components V πb η₁ = components V πb η₂ → η₁ = η₂
  strata : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.strata V πb).Finite
  chartAt : ∀ R ∈ V, R ≤ η → ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
      (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T πb A e Q y W a₀ ∧ spec A ⊆ V ∧ R ∈ spec A ∧
      (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) ∧ (∀ R₁ ∈ spec A, ∀ ρ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.strata V πb, R₁ ≤ ρ → R ≤ ρ)
  radicalIn_blowupChart : ∀ J : IdealSheaf k K, IsCoherentIdeal V J → (∀ R ∈ V, ¬ R ≤ η → (1 : K) ∈ J R) →
      ∀ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T πb A e Q y W a₀ → spec A ⊆ V →
      ∀ Γ : Set (Fin r → ℤ), IsGeneratedOn A J (laurentMonomial e '' Γ) → Γ.Finite → Γ ⊆ Q → ∀ j ∈ Γ,
      ∀ R₁ ∈ spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)), radicalIn R₁ (πb R₁) = radicalIn R₁ {laurentMonomial e a₀}

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_mul (hL : OrdIsMonoidValuation k) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ boundaryMonoid π ξ)
    (hm' : m' ∈ boundaryMonoid π ξ) : ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL K π ξ hξ hc).1 m hm m' hm').1

theorem ord_nonneg (hL : OrdIsMonoidValuation k) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    0 ≤ ord π ξ m :=
  ((hL K π ξ hξ hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : OrdIsMonoidValuation k) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  ((hL K π ξ hξ hc).1 m hm m hm).2.2.2

theorem ord_unit_mul (hL : OrdIsMonoidValuation k) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x :=
  (hL K π ξ hξ hc).2 u hu x

theorem ord_pow (hL : OrdIsMonoidValuation k) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) (hπ : π ξ ⊆ ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ)
    (n : ℕ) : ord π ξ (m ^ n) = n * ord π ξ m := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h0 := (ord_eq_zero_iff_isUnitIn hL hξ hc (one_mem_boundaryMonoid hπ)).2 (NormalAffineChart.isUnitIn_one ξ)
    simp [h0]
  | succ n ih =>
    rw [pow_succ, ord_mul hL hξ hc (pow_mem_boundaryMonoid hπ hm n) hm, ih]
    push_cast
    ring
end
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K}

theorem boundaryIdeal_subset (hGS : StarSubdivisionSetting T πb V η) (R : Subalgebra k K) : πb R ⊆ R := hGS.sub R

theorem boundaryIdeal_eq_spanIn_of_le (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : πb R' = spanIn R' (πb R) :=
  hI.gen hGS.var hGS.idl hR hR' hle

theorem boundaryMonoid_subset_of_le (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : boundaryMonoid πb R ⊆ boundaryMonoid πb R' :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.boundaryMonoid_subset_of_le hle (boundaryIdeal_eq_spanIn_of_le hI hGS hR hR' hle)
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
