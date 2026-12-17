import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

theorem gradedSub_eq_sum_component {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x : S) :
    x = ∑ l ∈ (x : Laurent R r).coeff.support,
      (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (x : Laurent R r)]
  rfl

theorem gradedSub_component_isHomogeneous (x : Laurent R r) (l : Fin r → ℤ) :
    (Laurent.component x l).IsHomogeneousOfDegree l :=
  Laurent.monomial_isHomogeneousOfDegree _ _

theorem gradedSub_le_homogeneousCore {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (a : Ideal S) (ha : IsHomogeneousIdealOf a) : a ≤ homogeneousCore a := by
  intro x hx
  rw [gradedSub_eq_sum_component hS x]
  exact Ideal.sum_mem _ fun l _ => Ideal.subset_span
    ⟨ha x hx l _, l, gradedSub_component_isHomogeneous _ _⟩

theorem gradedSub_minimalPrime_isHomogeneous {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (a : Ideal S) (ha : IsHomogeneousIdealOf a) (n : Ideal S)
    (hn : n ∈ a.minimalPrimes) : IsHomogeneousIdealOf n := by
  have := hn.1.1
  obtain ⟨hP, hH, -⟩ := homogeneousCore_isPrime hS n
  have hle : a ≤ homogeneousCore n := fun x hx => by
    rw [gradedSub_eq_sum_component hS x]
    exact Ideal.sum_mem _ fun l _ => Ideal.subset_span
      ⟨hn.1.2 (ha x hx l _), l, gradedSub_component_isHomogeneous _ _⟩
  have h2 : n ≤ homogeneousCore n := hn.2 ⟨hP, hle⟩ (homogeneousCore_le n)
  rwa [le_antisymm (homogeneousCore_le n) h2] at hH

theorem gradedSub_sInf_isHomogeneous {S : Subalgebra R (Laurent R r)} (F : Set (Ideal S))
    (hF : ∀ a ∈ F, IsHomogeneousIdealOf a) : IsHomogeneousIdealOf (sInf F) := by
  intro x hx l hl
  rw [Submodule.mem_sInf] at hx ⊢
  exact fun a haF => hF a haF x (hx a haF) l hl

theorem gradedSub_iInf_isHomogeneous {S : Subalgebra R (Laurent R r)} {ι : Sort*}
    (F : ι → Ideal S) (hF : ∀ i, IsHomogeneousIdealOf (F i)) : IsHomogeneousIdealOf (⨅ i, F i) := by
  intro x hx l hl
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i => hF i x (hx i) l hl

end LargeCharacteristic

end
