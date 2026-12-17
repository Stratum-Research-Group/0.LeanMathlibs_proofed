import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace TorusQuotientPullbackPrincipal
section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem spanIn_empty (S : Subalgebra k K) : spanIn S (∅ : Set K) = spanIn S {0} := by
  unfold spanIn
  rw [Submodule.span_empty, Submodule.span_zero_singleton]

theorem exists_pullToExtension_eq_spanIn_singleton (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    (hJ : ∀ R ∈ X, ∃ g, J R = spanIn R {g}) {R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra (comapBase (K := K) R₀)) :
    ∃ g, pullToExtension X J R₀ = spanIn R₀ {g} := by
  by_cases h2 : ∃ R₂ ∈ X, Dominates (comapBase (K := K) R₀) R₂
  · obtain ⟨R₂, hR₂, hd₂⟩ := h2
    obtain ⟨g, hg⟩ := hJ R₂ hR₂
    refine ⟨algebraMap K K' g, ?_⟩
    unfold pullToExtension spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩
      have he : R₃ = R₂ := hV.dom_eq hX hR₃ hR₂ hl hd₃ hd₂
      subst he
      rw [hg, WeightIdealPullback.mem_spanIn_singleton_iff] at hf
      obtain ⟨c, hc, rfl⟩ := hf
      have hcR : algebraMap K K' c ∈ R₀ := hd₂.1 hc
      rw [map_mul]
      exact Submodule.smul_mem _ (⟨_, hcR⟩ : R₀) (Submodule.subset_span rfl)
    · rw [Submodule.span_le]
      rintro x rfl
      apply Submodule.subset_span
      refine ⟨g, ⟨R₂, hR₂, hd₂, ?_⟩, rfl⟩
      rw [hg]
      exact Submodule.subset_span rfl
  · refine ⟨0, ?_⟩
    have : ((algebraMap K K') '' {f | ∃ R ∈ X, Dominates (comapBase (K := K) R₀) R ∧ f ∈ J R}) = ∅ := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, ⟨R₂, hR₂, hd, -⟩, -⟩
      exact h2 ⟨R₂, hR₂, hd⟩
    unfold pullToExtension
    rw [this]
    exact spanIn_empty R₀

end
end TorusQuotientPullbackPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
