import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TwistedSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem generator_ne_zero_of_isCoherentIdeal (hb : ChartAxioms k) {V' : PointSpace k K} {N : IdealSheaf k K} (hN : IsCoherentIdeal V' N) {A : Subalgebra k K}
    (hA : IsNormalAffineChart A) (hAV : spec A ⊆ V') {m : K} (hgen : ∀ R ∈ spec A, N R = spanIn R {m}) : m ≠ 0 := by
  rintro rfl
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hN A hA hAV
  have htop := hb.top hA.2.1
  have h1 : f ∈ N ⊤ := by rw [hS _ htop]; exact Submodule.subset_span hfS
  rw [hgen _ htop] at h1
  obtain ⟨c, -, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn h1
  exact hf0 (by rw [hc, mul_zero])

theorem ne_zero_of_isRadiusTorsorChartData (hb : ChartAxioms k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K} (hN : IsCoherentIdeal V' N)
    (hD : IsCoherentIdeal V' D) {A : Subalgebra k K} {m₁ m₂ : K} (hRadiusTorsorChartData : IsRadiusTorsorChartData G V' N D A m₁ m₂) : m₁ ≠ 0 ∧ m₂ ≠ 0 :=
  ⟨generator_ne_zero_of_isCoherentIdeal hb hN hRadiusTorsorChartData.1 hRadiusTorsorChartData.2.2.1 (fun R hR => (hRadiusTorsorChartData.2.2.2.2.2.2.2 R hR).1),
   generator_ne_zero_of_isCoherentIdeal hb hD hRadiusTorsorChartData.1 hRadiusTorsorChartData.2.2.1 (fun R hR => (hRadiusTorsorChartData.2.2.2.2.2.2.2 R hR).2)⟩

theorem comapBase_mem_spec_of_mem_spec_radiusTorsorChart (hb : ChartAxioms k) (hk : KrullDomainProperty k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K}
    (hN : IsCoherentIdeal V' N) (hD : IsCoherentIdeal V' D) {A : Subalgebra k K} {m₁ m₂ : K} (hRadiusTorsorChartData : IsRadiusTorsorChartData G V' N D A m₁ m₂)
    {r : ℕ} (hr : 0 < r) {T : K'} (hT : Transcendental K T) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) : comapBase R' ∈ spec A := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_isRadiusTorsorChartData hb hN hD hRadiusTorsorChartData
  exact LaurentAdjoin.comapBase_mem_spec_of_mem_spec_normalization hb hk hRadiusTorsorChartData.1 (RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hT) hR'

theorem radiusTorsorUnit_eq_mul_algebraMap_div {m₁ m₂ n₁ n₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (g₁ : n₁ ≠ 0) (g₂ : n₂ ≠ 0) :
    radiusTorsorUnit m₁ m₂ r T = radiusTorsorUnit n₁ n₂ r T * algebraMap K K' ((m₂ / n₂) * (n₁ / m₁)) := by
  unfold radiusTorsorUnit
  rw [mul_right_comm, ← map_mul]
  congr 2
  field_simp

theorem mem_spec_radiusTorsorChart_of_div_mem (hb : ChartAxioms k) (hv : VarietyProperties k) {W : PointSpace k K'} (hW : IsNormalVariety W) {R' : Subalgebra k K'}
    (hR' : R' ∈ W) {A otherBaseAlgebra : Subalgebra k K} {m₁ m₂ n₁ n₂ : K} {r : ℕ} {T : K'}
    (hsub : spec (radiusTorsorChart A m₁ m₂ r T) ⊆ W) (hR0 : R' ∈ spec (radiusTorsorChart otherBaseAlgebra n₁ n₂ r T))
    (hA : A ≤ comapBase R') (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (g₁ : n₁ ≠ 0) (g₂ : n₂ ≠ 0)
    (e₁ : m₁ / n₁ ∈ comapBase R') (e₁' : n₁ / m₁ ∈ comapBase R') (e₂ : m₂ / n₂ ∈ comapBase R') (e₂' : n₂ / m₂ ∈ comapBase R') :
    R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨C, hC, hRC, -⟩ := hv.pt hW hR'
  have hnorm : IsNormal R' := (hb.pt ⟨C, hC, hRC⟩).2.1
  have hle0 := RadiusTorsor.le_of_mem_spec hR0
  obtain ⟨hu0, hu0'⟩ := RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart otherBaseAlgebra n₁ n₂ r T
  have heq := radiusTorsorUnit_eq_mul_algebraMap_div (r := r) (T := T) (m₂ := m₂) (n₂ := n₂) h₁ g₁ g₂
  have heq' : (radiusTorsorUnit m₁ m₂ r T)⁻¹ = (radiusTorsorUnit n₁ n₂ r T)⁻¹ * algebraMap K K' ((n₂ / m₂) * (m₁ / n₁)) := by
    rw [heq, mul_inv, ← map_inv₀]
    congr 2
    field_simp
  refine hv.chart_mem hW hsub hR' (RadiusTorsorChart.radiusTorsorChart_le_of_isIntegrallyClosed hnorm hA ?_ ?_)
  · rw [heq]; exact mul_mem (hle0 hu0) (by rw [map_mul]; exact mul_mem e₂ e₁')
  · rw [heq']; exact mul_mem (hle0 hu0') (by rw [map_mul]; exact mul_mem e₂' e₁)

theorem mem_spec_radiusTorsorChart_of_comapBase_mem_spec (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K}
    {N D : IdealSheaf k K} (hN : IsCoherentIdeal V' N) (hD : IsCoherentIdeal V' D) {r : ℕ} (hr : 0 < r) {T : K'} (hT : Transcendental K T)
    {W : PointSpace k K'} (hW : IsNormalVariety W) (hWX : W = radiusTorsorOfIdeals G V' N D r T) {R' : Subalgebra k K'} (hR' : R' ∈ W)
    {A : Subalgebra k K} {m₁ m₂ : K} (hRadiusTorsorChartData : IsRadiusTorsorChartData G V' N D A m₁ m₂) (hRA : comapBase R' ∈ spec A) :
    R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) := by
  have hR'' := hR'
  rw [hWX] at hR''
  obtain ⟨otherBaseAlgebra, n₁, n₂, hTD0, hR0⟩ := hR''
  have htr0 := comapBase_mem_spec_of_mem_spec_radiusTorsorChart hb hk hN hD hTD0 hr hT hR0
  obtain ⟨h₁, h₂⟩ := ne_zero_of_isRadiusTorsorChartData hb hN hD hRadiusTorsorChartData
  obtain ⟨g₁, g₂⟩ := ne_zero_of_isRadiusTorsorChartData hb hN hD hTD0
  obtain ⟨hNm, hDm⟩ := hRadiusTorsorChartData.2.2.2.2.2.2.2 _ hRA
  obtain ⟨hNn, hDn⟩ := hTD0.2.2.2.2.2.2.2 _ htr0
  obtain ⟨e₁, e₁'⟩ := LaurentAdjoin.div_mem_and_div_mem_of_spanIn_eq h₁ g₁ (hNm.symm.trans hNn)
  obtain ⟨e₂, e₂'⟩ := LaurentAdjoin.div_mem_and_div_mem_of_spanIn_eq h₂ g₂ (hDm.symm.trans hDn)
  have hsub : spec (radiusTorsorChart A m₁ m₂ r T) ⊆ W := fun R'' h => by rw [hWX]; exact ⟨A, m₁, m₂, hRadiusTorsorChartData, h⟩
  exact mem_spec_radiusTorsorChart_of_div_mem hb hv hW hR' hsub hR0 (RadiusTorsor.le_of_mem_spec hRA) h₁ h₂ g₁ g₂ e₁ e₁' e₂ e₂'

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
