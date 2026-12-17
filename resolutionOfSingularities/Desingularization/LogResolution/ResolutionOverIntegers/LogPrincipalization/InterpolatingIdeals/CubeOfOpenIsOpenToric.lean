import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOpennessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeHomogeneousCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace IdealOfSpan
variable {k : Type u} [CommRing k]

theorem spec_nonempty {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) : (spec A).Nonempty := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  exact ⟨localizationAt A M, M, hM.isPrime, rfl⟩

theorem productAffineLine_empty {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (μ : K') : productAffineLine (∅ : PointSpace k K) μ = ∅ := by
  ext R'
  simp only [productAffineLine, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro A _ hA _
  obtain ⟨R, hR⟩ := spec_nonempty A
  exact hA hR

theorem normalizedBlowup_empty {K : Type u} [Field K] [Algebra k K] (J : IdealSheaf k K) : normalizedBlowup (∅ : PointSpace k K) J = ∅ := by
  ext R'
  simp [normalizedBlowup]

theorem cube_empty {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (π : IdealSheaf k K) (c₀ : ℕ) (μ : K') : cube (∅ : PointSpace k K) π c₀ μ = ∅ := by
  ext R'
  simp only [cube, productAffineLine_empty, normalizedBlowup_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and]

theorem isLocalSubalgebra_comapBase {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  have hx' : algebraMap K K' x ∈ R' := hx
  have key : ∀ y : K, IsUnitIn R' (algebraMap K K' y) → IsUnitIn (comapBase (K := K) R') y := by
    intro y ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by simp [h0]), ?_⟩
    show algebraMap K K' y⁻¹ ∈ R'
    rw [map_inv₀]; exact h3
  rcases h _ hx' with hu | hu
  · exact Or.inl (key x hu)
  · refine Or.inr (key (1 - x) ?_)
    rw [map_sub, map_one]; exact hu

end IdealOfSpan

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
