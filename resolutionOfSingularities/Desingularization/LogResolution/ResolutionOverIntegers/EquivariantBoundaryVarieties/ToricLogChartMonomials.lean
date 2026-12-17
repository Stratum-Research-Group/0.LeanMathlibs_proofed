import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem isOpenSubspace_self {V : PointSpace k K} (hV : IsNormalVariety V) : IsOpenSubspace V V := by
  obtain ⟨⟨s, -, -, hs, hVeq⟩, -⟩ := hV
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hVeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hVeq]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem subset_of_isCoherentIdeal {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K}
    (hR : R ∈ X) : π₀ R ⊆ R := by
  obtain ⟨-, hop⟩ := isOpenSubspace_self hX
  obtain ⟨A, hA, hRA, hAX⟩ := hop R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  exact spanIn_subset_self (hSA.trans (le_of_mem_spec hRA))

theorem pullback_subset {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    pullback X π₀ R ⊆ R := by
  apply spanIn_subset_self
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (subset_of_isCoherentIdeal hX hπ hR₀ hf)

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact NormalAffineChart.IsUnitIn.mul hx (NormalAffineChart.IsUnitIn.inv hy)

section
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem_of_isToricLogChart (h : IsToricLogChart T π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A := by
  exact h.2.2.2.2.2.1 a ha

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
