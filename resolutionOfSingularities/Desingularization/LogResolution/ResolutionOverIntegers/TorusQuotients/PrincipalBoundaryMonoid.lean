import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdealAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem pullback_eq_spanIn_of_dominates (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K} {R0 R S : Subalgebra Λ K}
    (hR0 : R0 ∈ X) (hlocR : IsLocalSubalgebra R) (hlocS : IsLocalSubalgebra S) (hdR : Dominates R R0) (hSR : Dominates S R) {T : Set K}
    (h : pullback X J R = spanIn R T) : pullback X J S = spanIn S T := by
  have eR := hI.pull_at (J := J) hX hR0 hlocR hdR
  rw [hI.pull_at (J := J) hX hR0 hlocS (dominates_trans hSR hdR)]
  rw [eR] at h
  apply subset_antisymm
  · exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (fun x hx => NormSphereGermAxioms.spanIn_subset_spanIn_of_le hSR.1 (fun y hy => Submodule.subset_span hy)
      (by rw [← h]; exact Submodule.subset_span hx))
  · exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (fun x hx => NormSphereGermAxioms.spanIn_subset_spanIn_of_le hSR.1 (fun y hy => Submodule.subset_span hy)
      (by rw [h]; exact Submodule.subset_span hx))

theorem spanIn_eq_spanIn_singleton_of_div_mem {S : Subalgebra Λ K} {T : Set K} {s : K} (hs : s ∈ T) (h : ∀ t ∈ T, t / s ∈ S) (hs0 : s ≠ 0) :
    spanIn S T = spanIn S {s} := by
  apply subset_antisymm
  · exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (fun t ht => mem_spanIn_singleton.2 ⟨t / s, h t ht, (div_mul_cancel₀ t hs0).symm⟩)
  · exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl (by rintro x rfl; exact Submodule.subset_span hs)

theorem one_mem_boundaryMonoid {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (hπ : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one]; exact EmptyNormSphere.mem_spanIn_singleton_one (hπ hf)⟩⟩

theorem pow_mem_boundaryMonoid {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ boundaryMonoid π R) (n : ℕ) :
    m ^ n ∈ boundaryMonoid π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_boundaryMonoid hπ
  | succ n ih => rw [pow_succ]; exact NormSphereGermAxioms.mul_mem_boundaryMonoid ih hm

theorem mem_boundaryMonoid_of_eq_spanIn_singleton {π J : IdealSheaf Λ K} {R : Subalgebra Λ K} {b : K} (hbR : b ∈ R) (hb0 : b ≠ 0)
    (h : J R = spanIn R {b}) (hcos : π R ⊆ radicalIn R (J R)) : b ∈ boundaryMonoid π R :=
  ⟨hbR, hb0, fun x hx => NormSphereGermAxioms.radicalIn_spanIn_singleton_subset (by rw [← h]; exact hcos hx)⟩

theorem mem_normalization {A : Subalgebra Λ K} {x : K} (hx : x ∈ A) : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A :=
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
