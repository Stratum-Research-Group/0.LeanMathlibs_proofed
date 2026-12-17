import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SplitChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def removeComponents {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) : Fin m → Set (Subalgebra k K) :=
  fun k => if k ∈ S then D k else D k \ ⋃ i ∈ S, D i

theorem removeComponents_subset {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) (k : Fin m) : removeComponents D S k ⊆ D k := by
  unfold removeComponents
  split_ifs
  · exact subset_rfl
  · exact Set.diff_subset

theorem iUnion_removeComponents {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) :
    (⋃ k, removeComponents D S k) = ⋃ k, D k := by
  apply le_antisymm
  · exact Set.iUnion_mono (removeComponents_subset D S)
  · intro O hO
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hO
    by_cases hkS : k ∈ S
    · exact Set.mem_iUnion.2 ⟨k, by simp [removeComponents, hkS, hk]⟩
    · by_cases hO' : O ∈ ⋃ i ∈ S, D i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO'
        obtain ⟨hiS, hOi⟩ := Set.mem_iUnion.1 hi
        exact Set.mem_iUnion.2 ⟨i, by simp [removeComponents, hiS, hOi]⟩
      · exact Set.mem_iUnion.2 ⟨k, by simp only [removeComponents, hkS, if_false]; exact ⟨hk, hO'⟩⟩

theorem boundaryIdealWithDivisors_removeComponents {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (removeComponents D S) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
  first
    | rw [iUnion_removeComponents]
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal; rw [iUnion_removeComponents])
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup.iUnion_removeComponents])
    | simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup.iUnion_removeComponents]

theorem restrictDivisors_removeComponents {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors (removeComponents D S) S = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S := by
  funext k
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors removeComponents
  split_ifs <;> rfl

theorem isSncWithDivisors_removeComponents {m : ℕ} {π : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} (S : Finset (Fin m))
    {R : Subalgebra k K} (h : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π (removeComponents D S) R := by
  refine ⟨by rw [boundaryIdealWithDivisors_removeComponents]; exact h.1, fun i => ?_⟩
  exact (h.2 i).anti (fun O hO => ⟨removeComponents_subset D S i hO.1, hO.2⟩)

theorem disjoint_removeComponents {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (S : Finset (Fin m)) :
    ∀ i ∈ S, ∀ k, k ∉ S → Disjoint (removeComponents D S i) (removeComponents D S k) := by
  intro i hi k hk
  simp only [removeComponents, hi, hk, if_true, if_false]
  rw [Set.disjoint_left]
  intro O hO hO'
  exact hO'.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, hO⟩⟩)

theorem isDivisorData_removeComponents {j : ℕ} {F : EquivariantBoundaryVariety k K j} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} (S : Finset (Fin m))
    (h : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F (removeComponents D S) :=
  ⟨fun i => ⟨(h.1 i).1.subset (removeComponents_subset D S i), fun O hO => (h.1 i).2 O (removeComponents_subset D S i hO)⟩,
    fun R hR h1 => isSncWithDivisors_removeComponents S (h.2 R hR h1)⟩

theorem unitMonomial_append_zero {r₁ b : ℕ} (e : Fin (r₁ + b) → Kˣ) (α₁ : Fin r₁ → ℤ) :
    unitMonomial e (Fin.append α₁ (0 : Fin b → ℤ)) = unitMonomial (fun i => e (Fin.castAdd b i)) α₁ := by
  unfold unitMonomial
  congr 1
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem pullback_eq_spanIn_of_dominates (hv : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (π : IdealSheaf k K) {R R₁ R₂ : Subalgebra k K}
    (hR₂ : R₂ ∈ X) (hd : Dominates R R₂) (hl : IsLocalSubalgebra R₁) (hdom : Dominates R₁ R) :
    pullback X π R₁ = spanIn R₁ (pullback X π R) := by
  have hS : {f | ∃ R' ∈ X, Dominates R₁ R' ∧ f ∈ π R'} = {f | ∃ R' ∈ X, Dominates R R' ∧ f ∈ π R'} := by
    ext f
    constructor
    · rintro ⟨R', hR', hd', hf⟩
      have hd₁ : Dominates R₁ R₂ := ⟨hd.1.trans hdom.1, hd.2.trans hdom.2⟩
      have := hv.dom_eq hX hR' hR₂ hl hd' hd₁
      subst this
      exact ⟨R', hR₂, hd, hf⟩
    · rintro ⟨R', hR', hd', hf⟩
      exact ⟨R', hR', ⟨hd'.1.trans hdom.1, hd'.2.trans hdom.2⟩, hf⟩
  unfold pullback
  rw [hS, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence.spanIn_spanIn_of_le hdom.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
