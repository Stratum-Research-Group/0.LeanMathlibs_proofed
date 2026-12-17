import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RadiusTorsorChartData
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable {k : Type u} [CommRing k]

theorem radicalIn_subset_of_mem_spanIn {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {m m₁ : L} (h : m ∈ spanIn R {m₁}) :
    radicalIn R {m} ⊆ radicalIn R {m₁} := by
  rintro f ⟨hfR, n, hn⟩
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨c', hc', hce'⟩ := mem_spanIn_singleton.1 h
  exact ⟨hfR, n, mem_spanIn_singleton.2 ⟨c * c', mul_mem hc hc', by rw [hce, hce']; ring⟩⟩

section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W Vt : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)}
  {mp : IdealSheaf k K'}

theorem map_mem_boundaryMonoid_of_mem_normalizedBlowup (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp)
    {R' : Subalgebra k K'} (hR' : R' ∈ normalizedBlowup F'.X mp) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ Vt)
    (hle : mapToExtensionField (K' := K') R₀ ≤ R') {h : K} (hh : h ∈ boundaryMonoid (pullback F.X F.π) R₀) :
    algebraMap K K' h ∈ boundaryMonoid (pullback F'.X F'.π) R' := by
  obtain ⟨hLoc, -, R₂, hR₂, hdom2, hsub, -⟩ := exists_radiusTorsorChartData_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  obtain ⟨hW, hVt, hne, -⟩ := hS
  obtain ⟨hVtvar, hπVt⟩ := isNormalVariety_and_isCoherentIdeal_of_isOpenSubspace hVar hIdealSheafProperties hNormalizedBlowupProperties hW hVt hne
  have hR0D : R₀ ≤ comapBase (K := K) R' := le_comapBase_of_mapToExtensionField_le hle
  obtain ⟨R₃, ⟨hR₃, hdom3⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates (isLocalSubalgebra_comapBase hLoc) hR0D
  obtain ⟨hR₃V, hle03⟩ := (hVar.gen hVtvar hR₀).1 hR₃
  have e32 : R₃ = R₂ := hVar.dom_eq hVtvar hR₃V hR₂ (isLocalSubalgebra_comapBase hLoc) hdom3 hdom2
  rw [e32] at hle03
  have hm2 : h ∈ boundaryMonoid (pullback F.X F.π) R₂ := LocalToricChart.mem_boundaryMonoid_of_le hIdealSheafProperties hVtvar hπVt hR₀ hR₂ hle03 hh
  refine ⟨hR0D hh.1, (map_ne_zero _).2 hh.2.1, hsub.trans (MonomialHull.spanIn_subset_radicalIn ?_)⟩
  rintro y ⟨f, hf, rfl⟩
  exact algebraMap_mem_radicalIn_of_mem hdom2.1 (hm2.2.2 hf)

theorem exists_radicalIn_generators_of_mem_normalizedBlowup (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp)
    {R' : Subalgebra k K'} (hR' : R' ∈ normalizedBlowup F'.X mp) : ∃ m₁ m₂ : K, ∃ u : K',
    pullback F'.X F'.π R' ⊆ radicalIn R' {algebraMap K K' m₁} ∧ pullback F'.X F'.π R' ⊆ radicalIn R' {algebraMap K K' m₂} ∧
    algebraMap K K' m₁ ∈ R' ∧ algebraMap K K' m₂ ∈ R' ∧ IsUnitIn R' u ∧ m₁ ≠ 0 ∧
    algebraMap K K' m₁ = algebraMap K K' m₂ * T ^ r * u⁻¹ := by
  obtain ⟨-, -, R₂, hR₂, hdom2, hsub, A, m₁, m₂, hRadiusTorsorChartData, hR₂A, hAup, hU⟩ := exists_radiusTorsorChartData_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  obtain ⟨-, -, -, -, -, -, htors, -⟩ := hS
  obtain ⟨⟨m, hm, hNm⟩, ⟨m', hm', hDm⟩⟩ := htors.2.2.2.2.2 R₂ hR₂
  obtain ⟨hN1, hD2⟩ := hRadiusTorsorChartData.2.2.2.2.2.2.2 R₂ hR₂A
  have hmm1 : m ∈ spanIn R₂ {m₁} := by rw [← hN1, hNm]; exact mem_spanIn_singleton.2 ⟨1, one_mem _, by ring⟩
  have hmm2 : m' ∈ spanIn R₂ {m₂} := by rw [← hD2, hDm]; exact mem_spanIn_singleton.2 ⟨1, one_mem _, by ring⟩
  have hm10 : m₁ ≠ 0 := by
    rintro rfl
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 hmm1
    exact hm.2.1 (by rw [hc, mul_zero])
  have hA1 : algebraMap K K' m₁ ∈ R' := hAup (Subalgebra.mem_map.2 ⟨m₁, hRadiusTorsorChartData.2.2.2.1, rfl⟩)
  have hA2 : algebraMap K K' m₂ ∈ R' := hAup (Subalgebra.mem_map.2 ⟨m₂, hRadiusTorsorChartData.2.2.2.2.1, rfl⟩)
  have hrad : ∀ {x : K}, pullback F.X F.π R₂ ⊆ radicalIn R₂ {x} → pullback F'.X F'.π R' ⊆ radicalIn R' {algebraMap K K' x} := by
    intro x hx
    refine hsub.trans (MonomialHull.spanIn_subset_radicalIn ?_)
    rintro y ⟨f, hf, rfl⟩
    exact algebraMap_mem_radicalIn_of_mem hdom2.1 (hx hf)
  refine ⟨m₁, m₂, _, hrad (hm.2.2.trans (radicalIn_subset_of_mem_spanIn hmm1)), hrad (hm'.2.2.trans (radicalIn_subset_of_mem_spanIn hmm2)), hA1, hA2, hU,
    hm10, ?_⟩
  have hm1' : algebraMap K K' m₁ ≠ 0 := (map_ne_zero _).2 hm10
  have hX : algebraMap K K' m₂ * T ^ r ≠ 0 := by
    intro h; apply hU.2.1; rw [map_div₀, div_mul_eq_mul_div, h, zero_div]
  rw [map_div₀, div_mul_eq_mul_div, inv_div, ← mul_div_assoc, mul_comm, mul_div_assoc, div_self hX, mul_one]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
