import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem point_mem_spec_chart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {U : S.Opens} (hU : IsAffineOpen U) (x : S) (hx : x ∈ U) :
    M.point x ∈ spec (chart M U (genericPoint_mem_of_mem hx)) :=
  (point_mem_spec_and_isUnitIn_iff_not_mem M hB U x hx (hU.primeIdealOf ⟨x, hx⟩).asIdeal (hU.isLocalization_stalk ⟨x, hx⟩)).1

noncomputable def sectionsToChart (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* chart M U h :=
  (sectionsToField M U h).codRestrict (chart M U h) (fun a => (mem_chart M).2 ⟨a, rfl⟩)

theorem exists_mem_eq_point_of_mem_spec_chart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U)
    (R : Subalgebra k K) (hR : R ∈ spec (chart M U h)) : ∃ x, x ∈ U ∧ R = M.point x := by
  obtain ⟨p, hp, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨p.comap (sectionsToChart M U h), Ideal.comap_isPrime _ _⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨hmem, hiff⟩ := point_mem_spec_and_isUnitIn_iff_not_mem M hB U (hU.fromSpec y) hy y.asIdeal (hU.isLocalization_stalk' y hy)
  refine ⟨hU.fromSpec y, hy, ?_⟩
  have hle : chart M U h ≤ M.point (hU.fromSpec y) := chart_le_point M U _ hy
  obtain ⟨p', hp', hiff', heq, -⟩ := hB.atPrime hle hmem
  rw [heq]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, sectionsToChart M U h b = a := by
    obtain ⟨b, hb⟩ := (mem_chart M).1 a.2
    exact ⟨b, Subtype.ext hb⟩
  rw [hiff']
  have := hiff b
  change _ ↔ ¬ IsUnitIn _ (sectionsToField M U h b)
  rw [this, not_not]
  exact Iff.rfl

theorem isFractionField_chart {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField (chart M U h) := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨sectionsToField M U h a, (mem_chart M).2 ⟨a, rfl⟩, sectionsToField M U h b, (mem_chart M).2 ⟨b, rfl⟩,
    fun h0 => hb0 (sectionsToField_injective M U h (h0.trans (map_zero _).symm)), ?_⟩
  rw [← e, map_div₀]
  rfl
end AffineCharts
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
