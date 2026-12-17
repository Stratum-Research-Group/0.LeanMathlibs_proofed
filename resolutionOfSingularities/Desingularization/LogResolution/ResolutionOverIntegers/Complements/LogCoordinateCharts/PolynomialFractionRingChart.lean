import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorDataChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem isChartPoint_of_mem_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hs A hA, hRA⟩

theorem exists_radiusTorsorChart_isUnitIn {j : ℕ} {F : EquivariantBoundaryVariety k K j} {F' : EquivariantBoundaryVariety k K' (j + 1)} {r : ℕ} {T : K'}
    (ht : IsRadiusTorsorFrame F F.X F.π unitIdeal r T F') {R' : Subalgebra k K'} (hR' : R' ∈ F'.X) :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A m₁ m₂ ∧ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) ∧ m₁ ≠ 0 ∧
      IsUnitIn R' (algebraMap K K' m₂) ∧ IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r) ∧
      (IsUnitIn R' (T ^ r) → IsUnitIn R' (algebraMap K K' m₁)) := by
  obtain ⟨-, -, hX, -, -, -, -, hu⟩ := ht
  have hR'' := hR'
  rw [hX] at hR''
  obtain ⟨A, m₁, m₂, hTD, hspec⟩ := hR''
  have huR := hu A m₁ m₂ hTD R' hspec
  refine ⟨A, m₁, m₂, hTD, hspec, ?_⟩
  obtain ⟨-, -, hAV, hm₁A, hm₂A, -, -, hgen⟩ := hTD
  have hAR : ∀ a ∈ A, algebraMap K K' a ∈ R' := fun a ha =>
    algebraMap_mem_of_mem_spec_normalization (S := {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹}) rfl hspec ha
  have hL : IsLocalSubalgebra (comapBase (K := K) R') := isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hspec).1
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hL (fun a ha => hAR a ha)
  obtain ⟨-, hg2⟩ := hgen R0 hR0
  have hm₂R0 : m₂ ∈ R0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR0 hm₂A
  have hm₂U : IsUnitIn R0 m₂ := isUnitIn_of_one_mem_spanIn hm₂R0 (by rw [← hg2]; exact one_mem R0)
  have hm₂U' : IsUnitIn R' (algebraMap K K' m₂) := isUnitIn_algebraMap_of_isUnitIn_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hdom.1 hm₂U)
  have hm₁0 : m₁ ≠ 0 := by
    rintro rfl; apply huR.2.1; simp
  refine ⟨hm₁0, hm₂U', huR, fun hT => ?_⟩
  have e2 : algebraMap K K' m₁ = T ^ r * algebraMap K K' m₂ * (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ := by
    have h1 : algebraMap K K' m₁ ≠ 0 := (_root_.map_ne_zero _).mpr hm₁0
    have h2 : algebraMap K K' m₂ ≠ 0 := hm₂U'.2.1
    have h3 : T ^ r ≠ 0 := hT.2.1
    rw [map_div₀]; field_simp
  rw [e2]; exact isUnitIn_mul (isUnitIn_mul hT hm₂U') (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.inv huR)

end

section
variable {k K K' L' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra K K']
  [Algebra k K'] [IsScalarTower k K K'] [Field L'] [Algebra k L']
variable {w : LocalSeminorm k K} {T : K'} {ψ : (w.R)[X] →+* L'} {W : Subalgebra k L'}

theorem radiusTorsorChart_le_polynomialFractionRing (hb : ChartAxioms k) {hT : Transcendental K T} [IsLocalRing w.R] [IsIntegrallyClosed w.R]
    [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤) (hTX : IsUnitIn W (ψ X)) {A : Subalgebra k K}
    {m₁ m₂ : K} {r : ℕ} (hAw : A ≤ w.R) (h12 : m₁ / m₂ ∈ w.R) (h21 : m₂ / m₁ ∈ w.R) :
    radiusTorsorChart A m₁ m₂ r T ≤ polynomialFractionRing w T ψ W hT := by
  apply normalization_le_of_le _ (mem_polynomialFractionRing_of_isIntegral hTK)
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := hx
    exact algebraMap_mem_polynomialFractionRing (hAw ha)
  · rcases hx with rfl | hx
    · exact mul_mem (algebraMap_mem_polynomialFractionRing h21) (pow_mem T_mem_polynomialFractionRing r)
    · rw [Set.mem_singleton_iff.1 hx, mul_inv, ← map_inv₀, inv_div, ← inv_pow]
      exact mul_mem (algebraMap_mem_polynomialFractionRing h12) (pow_mem (T_inv_mem_polynomialFractionRing hTX) r)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
