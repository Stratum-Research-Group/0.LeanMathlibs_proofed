import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PullbackRadical
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem pullback_comapBase_eq_span (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (hI : IdealSheafProperties k)
    (H : WeightIdealProductDescent.TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) {S : Subalgebra k K'} (hS : IsLocalSubalgebra S) {R₂ : Subalgebra k K'}
    (hR₂ : R₂ ∈ F'.X) (hd₂ : Dominates S R₂) {h₀ : K} (hh₀ : h₀ ≠ 0)
    (hpi : pullback F'.X F'.π S = spanIn S {algebraMap K K' h₀}) :
    pullback F.X F.π (comapBase (K := K) S) = spanIn (comapBase (K := K) S) {h₀} := by
  have hV'v := WeightIdealProductDescent.isNormalVariety_of_torsorDescentHypotheses hV hM H
  have hlD : IsLocalSubalgebra (comapBase (K := K) S) := CubeExtension.isLocalSubalgebra_comapBase hS
  obtain ⟨R₃, hR₃, hd₃⟩ := WeightIdealProductDescent.exists_mem_dominates_comapBase_of_dominates hB H hR₂ hd₂
  obtain ⟨J, -, hWeq⟩ := H.1
  have hR₃W : R₃ ∈ W := H.2.1.1 hR₃
  rw [hWeq] at hR₃W
  have hl₃ : IsLocalSubalgebra R₃ := by
    obtain ⟨-, -, -, -, -, A, -, hRA, -⟩ := hR₃W
    exact (hB.spec_iff.mp hRA).1
  obtain ⟨R₄, hR₄, hd₄⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup hR₃W
  have hd₄' : Dominates (comapBase (K := K) S) R₄ := CoherentIdeal.dominates_trans hd₃ hd₄
  have hdown : pullback F.X F.π (comapBase (K := K) S) = spanIn (comapBase (K := K) S) (F.π R₄) :=
    hI.pull_at F.var hR₄ hlD hd₄'
  have h3 : pullback F.X F.π R₃ = spanIn R₃ (F.π R₄) := hI.pull_at F.var hR₄ hl₃ hd₄
  have hup : pullback F'.X F'.π S = spanIn S (algebraMap K K' '' F.π R₄) := by
    rw [← WeightIdealProductDescent.pullToExtension_pullback_eq_pullback_boundaryIdeal hB hV hM H hS hR₂ hd₂]
    unfold pullToExtension spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨g, ⟨R₅, hR₅, hd₅, hg⟩, rfl⟩
      have he : R₅ = R₃ := hV.dom_eq hV'v hR₅ hR₃ hlD hd₅ hd₃
      subst he
      rw [h3] at hg
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hd₃.1 hg
    · rw [Submodule.span_le]
      rintro x ⟨g, hg, rfl⟩
      apply Submodule.subset_span
      refine ⟨g, ⟨R₃, hR₃, hd₃, ?_⟩, rfl⟩
      rw [h3]; exact Submodule.subset_span hg
  rw [hup] at hpi
  have hh0' : algebraMap K K' h₀ ≠ 0 := (map_ne_zero _).mpr hh₀
  obtain ⟨t, ⟨g, hg, rfl⟩, ht0, hteq⟩ := TorusQuotientPrincipal.exists_mem_spanIn_eq_spanIn_singleton hS hh0' hpi
  rw [hdown]
  apply TranscendentalLastCoordinate.spanIn_eq_of_subset
  · intro x hx
    have hx' : algebraMap K K' x ∈ spanIn S {algebraMap K K' h₀} := by
      rw [← hpi]; exact Submodule.subset_span ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hce⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.1 hx'
    rw [WeightIdealPullback.mem_spanIn_singleton_iff]
    refine ⟨x / h₀, ?_, (div_mul_cancel₀ x hh₀).symm⟩
    change algebraMap K K' (x / h₀) ∈ S
    rw [map_div₀, hce, mul_div_assoc, div_self hh0', mul_one]; exact hc
  · rw [Set.singleton_subset_iff]
    have hg0 : g ≠ 0 := by rintro rfl; exact ht0 (map_zero _)
    have hh : algebraMap K K' h₀ ∈ spanIn S {algebraMap K K' g} := by
      rw [← hteq, hpi]; exact Submodule.subset_span rfl
    obtain ⟨c, hc, hce⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.1 hh
    have hq : h₀ / g ∈ comapBase (K := K) S := by
      change algebraMap K K' (h₀ / g) ∈ S
      rw [map_div₀, hce, mul_div_assoc, div_self ((map_ne_zero _).mpr hg0), mul_one]; exact hc
    rw [← div_mul_cancel₀ h₀ hg0]
    exact Submodule.smul_mem _ (⟨_, hq⟩ : comapBase (K := K) S) (Submodule.subset_span hg)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
