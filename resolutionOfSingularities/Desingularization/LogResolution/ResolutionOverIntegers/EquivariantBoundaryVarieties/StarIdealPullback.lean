import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.WeightedOrderSum
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K}

theorem pullback_subset_of_isGoodLogSetting (hGS : IsGoodLogSetting X π₀ V) (R : Subalgebra k K) : pullback X π₀ R ⊆ R :=
  pullback_subset hGS.1 hGS.2.1 R

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) : IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl hGS.1 (isOpenSubspace_self hGS.2.2.1) hGS.2.2.2.1 hGS.2.1).1

theorem pullback_eq_spanIn_of_le (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : pullback X π₀ R' = spanIn R' (pullback X π₀ R) :=
  hI.gen hGS.2.2.1 (isCoherentIdeal_pullback hI hGS) hR hR' hle

theorem boundaryMonoid_pullback_subset_of_le (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : boundaryMonoid (pullback X π₀) R ⊆ boundaryMonoid (pullback X π₀) R' :=
  boundaryMonoid_subset_of_le hle (pullback_eq_spanIn_of_le hI hGS hR hR' hle)

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (hle : A ≤ R) (S : Set K) : spanIn A S ⊆ spanIn R S := by
  intro x hx
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h : r • x = (⟨r, hle r.2⟩ : R) • x := rfl
    rw [h]
    exact Submodule.smul_mem _ _ hx

theorem subset_spanIn_of_isUnitIn_mem {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ spanIn R S) (hu : IsUnitIn R t) :
    (R : Set K) ⊆ spanIn R S := by
  intro x hx
  have h : x = (⟨x * t⁻¹, R.mul_mem hx hu.2.2⟩ : R) • t := by
    rw [Subalgebra.smul_def]
    change x = x * t⁻¹ * t
    field_simp [hu.2.1]
  rw [h]
  exact Submodule.smul_mem _ _ ht

theorem spanIn_boundaryMonoid_eq {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : spanIn R (boundaryMonoid π R) = R := by
  apply Set.Subset.antisymm (spanIn_subset_self fun m (hm : m ∈ boundaryMonoid π R) => hm.1)
  exact subset_spanIn_of_isUnitIn_mem (Submodule.subset_span (one_mem_boundaryMonoid hπ)) (NormalAffineChart.isUnitIn_one R)

theorem starIdeal_of_not_le {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ} (hπ : π R ⊆ R)
    (h : ¬ R ≤ η) : starIdeal V π η w N R = R := by
  unfold starIdeal
  have hs : {m | m ∈ boundaryMonoid π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)} = boundaryMonoid π R := by
    ext m
    simp [h]
  rw [hs, spanIn_boundaryMonoid_eq hπ]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact NormalAffineChart.isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact NormalAffineChart.IsUnitIn.mul ih h

theorem mem_spec_of_le_of_mem (hB : ChartAxioms k) (hVar : VarietyProperties k) (hV : IsNormalVariety V) {A R R' : Subalgebra k K}
    (hRA : R ∈ spec A) (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') : R' ∈ spec A :=
  hB.trans hRA ((hVar.gen hV hR).2 ⟨hR', hle⟩)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
