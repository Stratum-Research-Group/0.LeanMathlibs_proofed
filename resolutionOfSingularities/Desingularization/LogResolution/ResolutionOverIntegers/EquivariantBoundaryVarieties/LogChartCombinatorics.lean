import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FacetFunctional
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

theorem inv_laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : (laurentMonomial e a)⁻¹ = laurentMonomial e (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, add_neg_cancel, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_zero]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, ← inv_laurentMonomial, div_eq_mul_inv]

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_laurentMonomial_of_neg_mem (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) (hna : -a ∈ Q) : IsUnitIn R (laurentMonomial e a) :=
  ⟨le_of_mem_spec hR (laurentMonomial_mem_of_isToricLogChart h ha), Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, by
    rw [inv_laurentMonomial]; exact le_of_mem_spec hR (laurentMonomial_mem_of_isToricLogChart h hna)⟩
end

structure LogChartCombinatorialData {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (R : Subalgebra k K) where
  n : ℕ
  f : Fin n → Subalgebra k K
  φ : Fin n → ((Fin r → ℤ) →+ ℤ)
  wt : Fin n → ℚ
  mem : ∀ i, f i ∈ components V π R
  surj : ∀ ξ ∈ components V π R, ∃ i, f i = ξ
  ordE : ∀ i a, ord π (f i) (laurentMonomial e a) = φ i a
  wsumE : ∀ a ∈ Q, weightedOrderSum V π η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ)
  wnn : ∀ i, 0 ≤ wt i
  wpos : ∀ i, 0 < wt i ↔ f i ∈ components V π η
  memQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a
  pointed : ∀ a ∈ Q, -a ∈ Q → a = 0
  inj : Function.Injective φ
  facet : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)
  two : 2 ≤ {i | 0 < wt i}.ncard
  face : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i
  integ : ∀ a, ∃ z : ℤ, ∑ i, wt i * (φ i a : ℚ) = z

def LogChartCombinatorialData.ofCompsEq {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K}
    {w : components V π η → ℚ} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {R R₂ : Subalgebra k K}
    (D : LogChartCombinatorialData V π η w e Q R) (h : components V π R₂ = components V π R) : LogChartCombinatorialData V π η w e Q R₂ :=
  { D with mem := fun i => h ▸ D.mem i, surj := fun ξ hξ => D.surj ξ (h ▸ hξ) }

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K}

theorem laurentMonomial_mem_nonUnitsIn_of_ne_zero {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ nonUnitsIn R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
