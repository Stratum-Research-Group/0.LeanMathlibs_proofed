import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u

theorem exists_affineOpens_le_preimage {S S' : Scheme.{u}} (ν : S' ⟶ S) (w : S') :
    ∃ (V : S.affineOpens) (_ : ν.base w ∈ (V : S.Opens)) (U : S'.affineOpens) (_ : w ∈ (U : S'.Opens)),
      (U : S'.Opens) ≤ ν ⁻¹ᵁ (V : S.Opens) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν.base w)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUle⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ ν ⁻¹ᵁ V from hxV) (ν ⁻¹ᵁ V).isOpen
  exact ⟨⟨V, hV⟩, hxV, ⟨U, hU⟩, hwU, hUle⟩

theorem spanIn_subset_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K}
    (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro z hz
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}}
  [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S)

theorem pullback_idealOfSheaf_subset_point (hC : IsFunctionFieldCompatible M M' ν) (w : S') (hd : Dominates (M'.point w) (M.point (ν.base w)))
    (I : S.IdealSheafData) (V : S.affineOpens) (hV : ν.base w ∈ (V : S.Opens)) (U : S'.affineOpens)
    (hw : w ∈ (U : S'.Opens)) (e : (U : S'.Opens) ≤ ν ⁻¹ᵁ (V : S.Opens)) :
    pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) ⊆ M'.point w := by
  rw [pullback_idealOfSheaf_eq_spanIn M M' ν w hd I V hV]
  apply spanIn_subset_of_subset
  rintro _ ⟨a, -, rfl⟩
  rw [← stalkToField_germ_appLE M M' ν hC w V hV U hw e a]
  exact (mem_point M').mpr ⟨_, rfl⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
