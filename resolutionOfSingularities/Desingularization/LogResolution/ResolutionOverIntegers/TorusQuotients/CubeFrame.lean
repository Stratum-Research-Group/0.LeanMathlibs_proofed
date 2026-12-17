import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BaseRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_congr {W : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (w : LocalSeminorm k K) :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR) ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    have hs' : s = (⟨s, hS hs⟩ : R) • (1 : K) := by simp [Subalgebra.smul_def]
    rw [hs']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span h1

theorem isLogRegular_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) : IsLogRegular J R ↔ IsLogRegular J' R := by
  unfold IsLogRegular
  rw [h]

theorem isPrincipalAt_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) :
    IsPrincipalAt J R ↔ IsPrincipalAt J' R := by
  unfold IsPrincipalAt
  rw [h]

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt (unitIdeal : IdealSheaf k K) R := by
  refine ⟨1, ?_⟩
  show (R : Set K) = spanIn R {1}
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, rfl⟩
    simp [Subalgebra.smul_def]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pullToExtension_congr {X : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ X, J R = J' R) (R' : Subalgebra k K') :
    pullToExtension X J R' = pullToExtension X J' R' := by
  unfold pullToExtension
  congr 3
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem faithfulSMul_of_faithfulSMul [FaithfulSMul k K] : FaithfulSMul k K' :=
  (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
