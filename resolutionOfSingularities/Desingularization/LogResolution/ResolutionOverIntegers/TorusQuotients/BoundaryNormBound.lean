import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace IdealOfSpan
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem exists_isNormalAffineChart_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, hWe⟩, -⟩ := hW
  rw [hWe] at hR ⊢
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem hA⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  rw [hJS R hRA]
  exact spanIn_subset_of_subset (hSA.trans (le_of_mem_spec hRA))
end
end IdealOfSpan

namespace IdealOfSpan
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pullToExtension_subset {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (R' : Subalgebra k K') :
    pullToExtension X J R' ⊆ R' := by
  apply spanIn_subset_of_subset
  rintro _ ⟨g, ⟨R, hR, hd, hg⟩, rfl⟩
  have : g ∈ comapBase R' := hd.1 (subset_of_isCoherentIdeal hX hJ hR hg)
  simpa [comapBase] using this
end
end IdealOfSpan

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
