import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogRegularPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorReindexing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isSncAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : IsSncAt π R) : IsSncAt π' R := by
  unfold IsSncAt at *; rw [← h]; exact hs

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x; constructor
  · intro hx
    unfold spanIn at hx; rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    show (a : K) * 1 ∈ R
    rw [mul_one]; exact a.2
  · intro hx
    unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hx⟩, by show x * 1 = x; rw [mul_one]⟩

theorem spanIn_spanIn (R : Subalgebra k K) (T : Set K) : spanIn R (spanIn R T) = spanIn R T := by
  unfold spanIn; rw [Submodule.span_eq]

theorem iUnion_tail_subset {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) :
    (⋃ i, D (Fin.succ i)) ⊆ ⋃ i, D i := by
  intro O hO
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
  exact Set.mem_iUnion.2 ⟨i.succ, hi⟩

theorem iUnion_tail_eq_restrictDivisors {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) :
    (⋃ i, D (Fin.succ i)) = ⋃ i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0) i := by
  ext O; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.succ, ?_⟩
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors; rw [if_pos (by simp [Fin.succ_ne_zero])]; exact hi
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
      unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors at hi; rw [if_neg (by simp)] at hi
      exact absurd hi (Set.notMem_empty O)
    | succ j =>
      unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors at hi; rw [if_pos (by simp [Fin.succ_ne_zero])] at hi
      exact ⟨j, hi⟩

theorem allDivisorsIdeal_tail_eq_restrictDivisors {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i => D i.succ) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal; rw [iUnion_tail_eq_restrictDivisors]

theorem boundaryIdealWithDivisors_tail_eq_restrictDivisors (π : IdealSheaf k K) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (fun i => D i.succ) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors; rw [allDivisorsIdeal_tail_eq_restrictDivisors]

theorem allDivisorsIdeal_subset_tail {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i => D i.succ) R := by
  rintro f ⟨hf, H⟩
  exact ⟨hf, fun O hO hRO => H O (iUnion_tail_subset D hO) hRO⟩

theorem boundaryIdealWithDivisors_subset_tail (π : IdealSheaf k K) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (fun i => D i.succ) R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
  apply Submodule.span_mono
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b, allDivisorsIdeal_subset_tail D R hb, rfl⟩

theorem allDivisorsIdeal_eq_tail_of_not_le_first {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (R : Subalgebra k K)
    (h : ∀ O ∈ D 0, ¬ R ≤ O) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i => D i.succ) R := by
  apply Set.Subset.antisymm (allDivisorsIdeal_subset_tail D R)
  rintro f ⟨hf, H⟩
  refine ⟨hf, fun O hO hRO => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
  cases i using Fin.cases with
  | zero => exact absurd hRO (h O hi)
  | succ j => exact H O (Set.mem_iUnion.2 ⟨j, hi⟩) hRO

theorem boundaryIdealWithDivisors_eq_tail_of_not_le_first (π : IdealSheaf k K) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (R : Subalgebra k K)
    (h : ∀ O ∈ D 0, ¬ R ≤ O) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (fun i => D i.succ) R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul; rw [allDivisorsIdeal_eq_tail_of_not_le_first D R h]

theorem isMonomialIdealAt_of_subset {b b' J : IdealSheaf k K} {R : Subalgebra k K} (hb : b R ⊆ b' R) (h : IsMonomialIdealAt b' J R) :
    IsMonomialIdealAt b J R := by
  unfold IsMonomialIdealAt at *
  have hsub : J R ∩ boundaryMonoid b' R ⊆ J R ∩ boundaryMonoid b R := by
    rintro x ⟨hx, h1, h2, h3⟩
    exact ⟨hx, h1, h2, hb.trans h3⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [h] at hx
    exact Submodule.span_mono hsub hx
  · intro x hx
    have h2 : x ∈ spanIn R (J R) := Submodule.span_mono Set.inter_subset_left hx
    rw [h] at h2 ⊢
    rwa [spanIn_spanIn] at h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorReindexing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorReindexing

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isSncWithDivisors_of_tail_off_first_component : SncOfTailSncOffFirstComponent.{u} p := by
  intro K _ _ _ π m D R hoff h
  obtain ⟨hs, hsub⟩ := h
  refine ⟨isSncAt_congr (boundaryIdealWithDivisors_eq_tail_of_not_le_first π D R hoff).symm hs, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact fun O hO _ _ => absurd hO.2 (hoff O hO.1)
  | succ j => exact hsub j

theorem isLogBlowup_of_isLogBlowup_tail : LogBlowupOfTailDivisors.{u} p := by
  intro K _ _ _ π m D V V₁
  refine ⟨?_, ?_, fun R => ?_⟩
  · rintro ⟨J, hJ, hmono, hcos, rfl⟩
    exact ⟨J, hJ, fun R hR => isMonomialIdealAt_of_subset (boundaryIdealWithDivisors_subset_tail π D R) (hmono R hR), hcos, rfl⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt; rw [boundaryIdealWithDivisors_tail_eq_restrictDivisors]
  · have e : ∀ j : Fin m, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0) j.succ = D j.succ := fun j => by
      unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors; rw [if_pos (by simp [Fin.succ_ne_zero])]
    have e0 : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D (Finset.univ.erase 0) 0 = ∅ := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors; rw [if_neg (by simp)]
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors
    rw [boundaryIdealWithDivisors_tail_eq_restrictDivisors]
    constructor
    · rintro ⟨⟨hs, hsub⟩, hp⟩
      refine ⟨⟨hs, fun i => ?_⟩, hp⟩
      cases i using Fin.cases with
      | zero => rw [e0]; exact fun O hO _ _ => absurd hO.1 (Set.notMem_empty O)
      | succ j => rw [e j]; exact hsub j
    · rintro ⟨⟨hs, hsub⟩, hp⟩
      refine ⟨⟨hs, fun j => ?_⟩, hp⟩
      have := hsub j.succ
      rwa [e j] at this

theorem isSncWithDivisors_of_off_boundary : SncOffBoundaryOfModel.{u} p := by
  intro K _ _ _ F m D _hF hD W hW R hR h1
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  obtain ⟨hWv, -, -, hQ, -, hiff⟩ := hMo.var hW
  obtain ⟨hRX, h1X⟩ := (hiff R).1 ⟨hR, h1⟩
  have e1 : F.π R = (R : Set K) := LogRegularLocus.coherentIdeal_eq_of_one_mem hB F.var F.idl hRX h1X
  have e2 : pullback F.X F.π R = (R : Set K) := LogRegularLocus.coherentIdeal_eq_of_one_mem hB hWv hQ.1 hR h1
  obtain ⟨hs, hsub⟩ := hD.2 R hRX h1X
  refine ⟨⟨isSncAt_congr ?_ hs, hsub⟩, ⟨1, ?_⟩⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul; rw [e1, e2]
  · rw [e2, spanIn_singleton_one]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
