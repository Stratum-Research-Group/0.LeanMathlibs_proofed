import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_mem_spanIn_of_mem_span {R : Subalgebra k K} {G : Set K} {x : R}
    (hx : x ∈ Ideal.span {x : R | (x : K) ∈ G}) : (x : K) ∈ spanIn R G := by
  unfold spanIn
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => simp
  | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
  | smul c y _ hy => simpa [Subalgebra.smul_def] using Submodule.smul_mem _ c hy

theorem mem_span_of_mem_spanIn {R : Subalgebra k K} {G : Set K} (hG : G ⊆ R) {y : K} (hy : y ∈ spanIn R G) :
    ∃ h : y ∈ R, (⟨y, h⟩ : R) ∈ Ideal.span {x : R | (x : K) ∈ G} := by
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact ⟨hG hy, Ideal.subset_span hy⟩
  | zero => exact ⟨R.zero_mem, (Ideal.span _).zero_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨h1, i1⟩ := hy
    obtain ⟨h2, i2⟩ := hz
    exact ⟨R.add_mem h1 h2, Ideal.add_mem _ i1 i2⟩
  | smul c y _ hy =>
    obtain ⟨h1, i1⟩ := hy
    exact ⟨R.mul_mem c.2 h1, Ideal.mul_mem_left _ c i1⟩

theorem isUnitIn_iff_not_mem_span {A R S : Subalgebra k K} (hR : R ∈ spec A) (hS : S ∈ spec A) (hRS : R ≤ S)
    {G : Set K} (hGR : G ⊆ R) (hI : (Ideal.span {x : R | (x : K) ∈ G}).IsPrime)
    (hGS : G ⊆ nonUnitsIn S) (hstrat : nonUnitsIn S ⊆ radicalIn S G) (x : A) :
    IsUnitIn S (x : K) ↔ (⟨x, le_of_mem_spec hR x.2⟩ : R) ∉ Ideal.span {x : R | (x : K) ∈ G} := by
  have hloc : IsLocalSubalgebra S := (NormalAffineChart.mem_spec_iff.1 hS).1
  have hlocOf : IsLocalizationOf A S := (NormalAffineChart.mem_spec_iff.1 hS).2
  have hspan : spanIn S G ⊆ nonUnitsIn S := fun y hy => by
    rw [← NormalAffineChart.spanIn_nonUnitsIn_eq hloc]
    exact Submodule.span_mono hGS hy
  have hnon : ∀ y : R, y ∈ Ideal.span {x : R | (x : K) ∈ G} → ¬ IsUnitIn S (y : K) := fun y hy hu =>
    (hspan (LocalToricChart.spanIn_subset_of_le hRS G (coe_mem_spanIn_of_mem_span hy))).2 hu
  constructor
  · intro hu hx
    exact hnon _ hx hu
  · intro hx
    by_contra hu
    have hxN : (x : K) ∈ nonUnitsIn S := ⟨hRS (le_of_mem_spec hR x.2), hu⟩
    obtain ⟨-, n, hn⟩ := hstrat hxN
    obtain ⟨b, hb, hbu, hbm⟩ := (NormalAffineChart.mem_spanIn_iff_of_isLocalizationOf hlocOf).1 hn
    have hbm' : b * (x : K) ^ n ∈ spanIn R G := LocalToricChart.spanIn_subset_of_le (le_of_mem_spec hR) G hbm
    obtain ⟨hmemR, hI'⟩ := mem_span_of_mem_spanIn hGR hbm'
    have hprod : (⟨b, le_of_mem_spec hR hb⟩ : R) * (⟨x, le_of_mem_spec hR x.2⟩ : R) ^ n ∈
        Ideal.span {x : R | (x : K) ∈ G} := by
      convert hI' using 1
    rcases hI.mem_or_mem hprod with h | h
    · exact hnon _ h hbu
    · exact hx (hI.mem_of_pow_mem n h)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
