import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricLogChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

theorem spanIn_pullback (X : PointSpace k K) (π₀ : IdealSheaf k K) (R : Subalgebra k K) : spanIn R (pullback X π₀ R) = pullback X π₀ R := by
  unfold pullback spanIn
  rw [Submodule.span_eq]

section
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem_of_isToricLogChart (h : IsToricLogChart T π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A := by
  exact h.2.2.2.2.2.1 a ha

theorem laurentMonomial_mem_boundaryMonoid (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) (hπ : π R ⊆ R)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ boundaryMonoid π R := by
  have hAR := le_of_mem_spec hR
  have hc := h
  obtain ⟨-, -, -, -, -, -, -, hn, hrad⟩ := hc
  refine ⟨hAR (laurentMonomial_mem_of_isToricLogChart h ha), Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad R hR] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial e (m • a₀ - a) ∈ R := hAR (laurentMonomial_mem_of_isToricLogChart h hm)
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e a * laurentMonomial e (m • a₀ - a) := by
    rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add]
    congr 1
    abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by
    rw [← hg]
    rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial e (m • a₀ - a)) * laurentMonomial e a = _
  rw [mul_pow, ← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul, hsplit]
  ring

theorem exists_isUnitIn_div_laurentMonomial (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogCoord : MonomialEqUnitMulLogCoordMonomial k) (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K}
    (hR : R ∈ spec A) {m : K} (hm : m ∈ boundaryMonoid π R) : ∃ a ∈ Q, IsUnitIn R (m / laurentMonomial e a) := by
  have hpt : IsChartPoint R := ⟨A, h.1, hR⟩
  by_cases h1 : (1 : K) ∈ spanIn R (π R)
  · refine ⟨0, Q.zero_mem, ?_⟩
    rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_zero, div_one]
    obtain ⟨-, n, hn⟩ := spanIn_subset_radicalIn hm.2.2 h1
    rw [one_pow] at hn
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
    have hg' : (g : K) * m = 1 := hg
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = (g : K) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm.2.1]
      exact hg'
    rw [this]
    exact g.2
  obtain ⟨C, φ, -, hCQ, -, hratio⟩ := hCG K π A r c d e Q y W a₀ h R hR h1
  obtain ⟨b, hb, hu⟩ := hMonomialEqUnitMulLogCoord K π R hpt C m hm
  rw [hCQ] at hb
  obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
  refine ⟨a, ha, ?_⟩
  have h1 := isUnitIn_div hu (hratio a)
  have hne1 : laurentMonomial C.e (φ a) ≠ 0 := Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _
  have hne2 : laurentMonomial e a ≠ 0 := Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _
  have : m / laurentMonomial C.e (φ a) / (laurentMonomial e a / laurentMonomial C.e (φ a)) = m / laurentMonomial e a := by
    field_simp
  rwa [this] at h1
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
