import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CoordinateIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

def spanSingletonAddBoundary (μ : K') (π : IdealSheaf k K') : IdealSheaf k K' := idealAdd (spanSingleton μ) π

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} {μ : K'}
  {Fp : EquivariantBoundaryVariety k K' (j + 1)}

theorem isCoherentIdeal_of_isTorsorOf (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r)
    (hT : IsRadiusTorsorFrame F V' N D r μ Fp) :
    IsCoherentIdeal Fp.X (spanSingletonAddBoundary μ Fp.π) ∧ Fp.G.IsHomogeneousIdeal Fp.X (spanSingletonAddBoundary μ Fp.π) := by
  have hm : ∀ R ∈ Fp.X, μ ∈ R := fun R hR => coord_mem_of_mem_space hb hk hnf hH hT hR
  have hμI := isCoherentIdeal_coordIdeal hb hm (coord_ne_zero hT)
  exact ⟨(hI.ops hμI Fp.idl).2.1,
    (hI.ops_inv hμI (isInvariant_coordIdeal_of_mem_piece hb hm hT.2.2.2.2.2.2.1) Fp.πinv).2.1⟩

theorem isMonomialIdealAt_of_isTorsorOf (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hV' : IsNormalVariety V')
    (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r) (hT : IsRadiusTorsorFrame F V' N D r μ Fp)
    (hP : ∀ R₀ ∈ V', ∃ g, pullback F.X F.π R₀ = spanIn R₀ {g}) {R : Subalgebra k K'} (hR : R ∈ Fp.X) :
    IsMonomialIdealAt Fp.π (spanSingletonAddBoundary μ Fp.π) R := by
  obtain ⟨A, m₁, m₂, hD, hRA, hR0A, hR0, hc, h1, h2, -⟩ := exists_torsorChart_of_mem hb hk hnf hH hT hR
  have hl : IsLocalSubalgebra R := (hb.pt ⟨_, hc, hRA⟩).1
  have hμ := coord_ne_zero hT
  have hμR := coord_mem_of_mem_space hb hk hnf hH hT hR
  obtain ⟨g, hg⟩ := hP _ hR0
  have hπR := boundaryIdeal_eq_spanIn_algebraMap hv hV' hT hR hR0 hl hg
  obtain ⟨m, hmM, hNm⟩ := (hH.2.2.2.2.2.2.2.2.2.2 _ hR0).1
  have hN1 := (hD.2.2.2.2.2.2.2 _ hR0A).1
  have hgπ : g ∈ pullback F.X F.π (comapBase (K := K) R) := by rw [hg]; exact subset_spanIn rfl
  obtain ⟨hgR, n, hgn⟩ := hmM.2.2 hgπ
  have hmm : m ∈ spanIn (comapBase (K := K) R) {m₁} := by rw [← hN1, hNm]; exact subset_spanIn rfl
  obtain ⟨c, hc1⟩ := mem_spanIn_singleton.1 hgn
  obtain ⟨c', hc2⟩ := mem_spanIn_singleton.1 hmm
  have hm₂ : algebraMap K K' m₂ ∈ R := RadiusTorsor.le_of_mem_spec hR0A hD.2.2.2.2.1
  have hui : (radiusTorsorUnit m₁ m₂ r μ)⁻¹ ∈ R :=
    RadiusTorsor.le_of_mem_spec hRA (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r μ).2
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hH.2.2.2.2.1; omega⟩
  have hgrad : algebraMap K K' g ∈ radicalIn R {μ} := by
    refine ⟨hgR, n, mem_spanIn_singleton.2 ⟨⟨algebraMap K K' ((c : K) * c' * m₂) * (radiusTorsorUnit m₁ m₂ r μ)⁻¹ * μ ^ r',
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ hui) (Subalgebra.pow_mem _ hμR _)⟩, ?_⟩⟩
    · rw [map_mul, map_mul]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ c.2 c'.2) hm₂
    · show algebraMap K K' ((c : K) * c' * m₂) * (radiusTorsorUnit m₁ m₂ r μ)⁻¹ * μ ^ r' * μ = algebraMap K K' g ^ n
      have e : μ ^ r' * μ = μ ^ r := by rw [hr', pow_succ]
      rw [mul_assoc, mul_assoc, e, mul_comm ((radiusTorsorUnit m₁ m₂ r μ)⁻¹), pow_mul_inv_eq_algebraMap_div h1 h2 hμ, ← map_mul, ← map_pow,
        ← hc1, ← hc2]
      congr 1
      field_simp
  have hμM : μ ∈ boundaryMonoid Fp.π R :=
    ⟨hμR, hμ, by rw [hπR]; exact CubeExtension.spanIn_subset_radicalIn (Set.singleton_subset_iff.2 hgrad)⟩
  have hμJ : μ ∈ spanSingletonAddBoundary μ Fp.π R := subset_spanIn (Or.inl (subset_spanIn rfl))
  have hgJ : algebraMap K K' g ∈ spanSingletonAddBoundary μ Fp.π R := subset_spanIn (Or.inr (by rw [hπR]; exact subset_spanIn rfl))
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · show spanIn R (spanIn R {μ} ∪ Fp.π R) ⊆ _
    rw [hπR]
    refine spanIn_subset_of_subset_spanIn (Set.union_subset (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (subset_spanIn ⟨hμJ, hμM⟩)))
      (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 ?_)))
    by_cases h0 : algebraMap K K' g = 0
    · rw [h0]; exact (Submodule.span R _).zero_mem
    · refine subset_spanIn ⟨hgJ, hgR, h0, ?_⟩
      rw [hπR]
      exact CubeExtension.spanIn_subset_radicalIn (Set.singleton_subset_iff.2 ⟨hgR, 1, by rw [pow_one]; exact subset_spanIn rfl⟩)
  · exact spanIn_subset_of_subset_spanIn (fun x hx => hx.1)

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
