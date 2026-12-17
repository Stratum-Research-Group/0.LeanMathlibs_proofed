import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.BoundaryMonoidGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.PrincipalUnitRatioLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  apply le_antisymm
  · intro x hx
    have hsub : ((Submodule.span R S : Submodule R K) : Set K) ⊆
        (Submodule.span R' S : Submodule R' K) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        have := Submodule.smul_mem (Submodule.span R' S) (⟨(r : K), hle r.2⟩ : R') ha
        simpa [Subalgebra.smul_def] using this
    exact (Submodule.span_le (p := Submodule.span R' S)).mpr hsub hx
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_eq_of_le_of_spanIn_eq {R R' : Subalgebra k K} (hle : R ≤ R') {S T : Set K}
    (h : spanIn R S = spanIn R T) :
    spanIn R' S = spanIn R' T := by
  rw [← spanIn_spanIn_of_le hle S, h, spanIn_spanIn_of_le hle T]

theorem v_zero (w : LocalSeminorm k K) : w.v 0 = 0 := by
  have h := (w.supp 0 w.R.zero_mem).2
  exact h (fun hu => hu.2.1 rfl)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pullUp_eq_spanIn_pullUp_of_dominates [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K)
    {R R' : Subalgebra k K'} {R1 : Subalgebra k K} (hR1 : R1 ∈ X) (hd1 : Dominates (comapBase (K := K) R) R1)
    (hdom : Dominates R' R) (hl : IsLocalSubalgebra (comapBase (K := K) R')) :
    pullToExtension X J R' = spanIn R' (pullToExtension X J R) := by
  have hS : {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R') R2 ∧ f ∈ J R2} =
      {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R) R2 ∧ f ∈ J R2} := by
    ext f
    constructor
    · rintro ⟨R2, hR2, hd2, hf⟩
      have := hv.dom_eq hX hR2 hR1 hl hd2 (dominates_trans (dominates_comapBase hdom) hd1)
      subst this
      exact ⟨R2, hR2, hd1, hf⟩
    · rintro ⟨R2, hR2, hd2, hf⟩
      exact ⟨R2, hR2, dominates_trans (dominates_comapBase hdom) hd2, hf⟩
  unfold pullToExtension
  rw [hS]
  exact (spanIn_spanIn_of_le hdom.1 _).symm

theorem exists_dominates_comapBase_of_ne_zero {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K'} {x : K'}
    (hx : x ∈ pullToExtension X J R) (h0 : x ≠ 0) : ∃ R1 ∈ X, Dominates (comapBase (K := K) R) R1 := by
  by_contra hno
  push Not at hno
  have hempty : {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R) R2 ∧ f ∈ J R2} = ∅ := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨R2, hR2, hd2, -⟩
    exact hno R2 hR2 hd2
  unfold pullToExtension at hx
  rw [hempty, Set.image_empty] at hx
  unfold spanIn at hx
  rw [Submodule.span_empty] at hx
  exact h0 ((Submodule.mem_bot _).1 hx)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isNormalVariety_of_isRegularInvariantOpenOfModel [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} (h : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I V) : IsNormalVariety V := by
  obtain ⟨hQ, hop, hne, -, -⟩ := h
  have hvar := (hNV K j F F.X I F.var F.inv hQ.1 hQ.2.1).1
  exact hv.openVar _ _ _ hvar hop hne
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
