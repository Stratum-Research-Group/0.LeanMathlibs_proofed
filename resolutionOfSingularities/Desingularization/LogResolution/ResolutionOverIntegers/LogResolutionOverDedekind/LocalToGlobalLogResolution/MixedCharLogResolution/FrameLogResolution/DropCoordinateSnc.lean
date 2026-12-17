import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DropCoordinate
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_boundaryIdealWithDivisors (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) :
    spanIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
  first
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorReindexing.spanIn_spanIn _ _)
    | (unfold idealMul; exact DivisorReindexing.spanIn_spanIn _ _)
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorReindexing.spanIn_spanIn _ _

theorem mul_mem_boundaryIdealWithDivisors {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K} {a b : K}
    (ha : a ∈ π R) (hb : b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R) : a * b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
  first
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    | (unfold idealMul spanIn; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)

theorem radicalIn_singleton_subset {R : Subalgebra k K} {T : Set K} {P : K} (hP : P ∈ radicalIn R T) : radicalIn R {P} ⊆ radicalIn R T := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨ρ, hρ, e⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨-, M, hM⟩ := hP
  refine ⟨hf, n * M, ?_⟩
  rw [pow_mul, e, mul_pow]
  unfold spanIn at hM ⊢
  have : ρ ^ M * P ^ M = (⟨ρ ^ M, R.pow_mem hρ M⟩ : R) • P ^ M := rfl
  rw [this]; exact Submodule.smul_mem _ _ hM

theorem mem_spanIn_singleton_trans {R : Subalgebra k K} {x z w : K} (hz : z ∈ spanIn R {x}) (hw : w ∈ spanIn R {z}) :
    w ∈ spanIn R {x} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hw
  exact mul_mem_spanIn_singleton hr hz

theorem mem_zero_or_mem_iUnion_succ {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra k K)} {O : Subalgebra k K}
    (h : O ∈ ⋃ i, D i) : O ∈ D 0 ∨ O ∈ ⋃ i : Fin m, D i.succ := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  cases i using Fin.cases with
  | zero => exact Or.inl hi
  | succ l => exact Or.inr (Set.mem_iUnion.2 ⟨l, hi⟩)

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSncAt_of_radicalIn_eq_dropCoordinate {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsChartPoint R) {πR : Set K} (C : LogCoordinates R πR)
    (hS : IsPositiveOrthant C) (j : Fin C.r) (hrad : radicalIn R (π R) = radicalIn R {∏ i, dropCoordinate C.boundaryEquation j i}) : IsSncAt π R := by
  have hxR : ∀ i, C.boundaryEquation i ∈ R := MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hx0 : ∀ i, C.boundaryEquation i ≠ 0 := fun i => Units.ne_zero _
  have hnu : ∀ i, C.boundaryEquation i ∈ nonUnitsIn R := boundaryEquation_mem_nonUnitsIn hpt C hS
  have h1 : (1 : K) ∉ nonUnitsIn R := fun h => h.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hiff : ∀ i, dropCoordinate C.boundaryEquation j i ∈ nonUnitsIn R ↔ i ≠ j := by
    intro i; unfold dropCoordinate
    by_cases h : i = j
    · simp only [if_pos h]; exact ⟨fun h' => absurd h' h1, fun h' => absurd h h'⟩
    · simp only [if_neg h]; exact ⟨fun _ => h, fun _ => hnu i⟩
  let y' : Fin (C.c + 1) → K := Fin.cons (C.boundaryEquation j) C.y
  have hy'R : ∀ l, y' l ∈ R := by
    intro l
    cases l using Fin.cases with
    | zero => simpa [y'] using hxR j
    | succ l => simpa [y'] using C.yR l
  have hQe : C.Q = LogRegularLocus.nonnegOrthant C.r := by ext a; exact hS a
  have he : C.e = LogRegularLocus.unitsOfNeZero C.boundaryEquation hx0 := by funext i; ext; rfl
  have hmax : nonUnitsIn R = spanIn R (Set.range C.boundaryEquation ∪ Set.range C.y) := by
    have hm := C.maxl
    rw [hQe, he, LogRegularLocus.spanIn_nonzero_monomials_union_eq C.boundaryEquation C.y hxR hx0] at hm
    exact hm
  have hset : dropCoordinate C.boundaryEquation j '' {i | dropCoordinate C.boundaryEquation j i ∈ nonUnitsIn R} ∪ Set.range y' = Set.range C.boundaryEquation ∪ Set.range C.y := by
    ext z; constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨l, rfl⟩)
      · have hij := (hiff i).1 hi
        left; exact ⟨i, by unfold dropCoordinate; rw [if_neg hij]⟩
      · cases l using Fin.cases with
        | zero => left; exact ⟨j, by simp [y']⟩
        | succ l => right; exact ⟨l, by simp [y']⟩
    · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · by_cases hij : i = j
        · subst hij; right; exact ⟨0, by simp [y']⟩
        · left; exact ⟨i, (hiff i).2 hij, by unfold dropCoordinate; rw [if_neg hij]⟩
      · right; exact ⟨l.succ, by simp [y']⟩
  have hcard : Nat.card {i // dropCoordinate C.boundaryEquation j i ∈ nonUnitsIn R} = C.r - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hr1 : 1 ≤ C.r := Nat.one_le_iff_ne_zero.2 (fun h => (h ▸ j).elim0)
  refine LogRegularLocus.isSncAt_of_boundaryEquations hpt (dropCoordinate C.boundaryEquation j) (dropCoordinate_mem hxR j) (fun i => ?_) hrad y' hy'R ?_ ?_
  · unfold dropCoordinate; split_ifs
    · exact one_ne_zero
    · exact hx0 i
  · rw [hset]; exact hmax
  · have e : C.r + C.c = C.r - 1 + (C.c + 1) := by omega
    rw [hcard, C.dim, e]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop
