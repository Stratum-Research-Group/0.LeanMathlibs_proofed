import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponentExpansion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

noncomputable def restrictExponent {r : ℕ} (S : Set (Fin r)) (a : Fin r → ℕ) : Fin r → ℕ := fun i => if i ∈ S then a i else 0

theorem restrictExponent_le {r : ℕ} (S : Set (Fin r)) (a : Fin r → ℕ) : restrictExponent S a ≤ a := by
  intro i; unfold restrictExponent; split_ifs <;> simp

theorem restrictExponent_mono {r : ℕ} (S : Set (Fin r)) {a b : Fin r → ℕ} (h : a ≤ b) : restrictExponent S a ≤ restrictExponent S b := by
  intro i; unfold restrictExponent; split_ifs
  · exact h i
  · exact le_rfl

theorem monomial_single {r : ℕ} (x : Fin r → K) (i : Fin r) : monomial x (Pi.single i 1) = x i := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem monomial_eq_mul_monomial_sub {r : ℕ} (x : Fin r → K) {a b : Fin r → ℕ} (h : a ≤ b) :
    monomial x b = monomial x a * monomial x (b - a) := by
  rw [← monomial_add, add_tsub_cancel_of_le h]

theorem boundaryEquation_mem {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hs : IsPositiveOrthant C) (i : Fin C.r) :
    C.boundaryEquation i ∈ R := by
  rw [← monomial_single C.boundaryEquation i]; exact monomial_mem C hs _

theorem monomial_mem_boundaryStratumIdeal {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) {S : Set (Fin r)}
    {b : Fin r → ℕ} {i : Fin r} (hi : i ∈ S) (hb : 0 < b i) : monomial x b ∈ boundaryStratumIdeal R x S := by
  have hle : Pi.single i 1 ≤ b := by
    intro j; by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Pi.single_apply, hj]
  rw [monomial_eq_mul_monomial_sub x hle, monomial_single]
  exact mul_comm (x i) _ ▸ mul_mem_spanIn (monomial_mem_of_forall_mem hx _) (subset_spanIn R _ ⟨i, hi, rfl⟩)

theorem eq_of_le_of_mem_minimalElements {r : ℕ} {E : Set (Fin r → ℕ)} {a b : Fin r → ℕ} (ha : a ∈ minimalElements E) (hb : b ∈ minimalElements E)
    (h : a ≤ b) : a = b := hb.2 a ha.1 h

section
variable {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R)
  (hcolon : ∀ E a, IsUpperSet E → {f | f ∈ R ∧ monomial x a * f ∈ monomialIdeal R x E} = monomialIdeal R x {b | b + a ∈ E})
  {E : Set (Fin r → ℕ)} (M : Finset (Fin r → ℕ)) (hM : (M : Set (Fin r → ℕ)) = minimalElements E)
  (c : (Fin r → ℕ) → K) (hc : ∀ a, c a ∈ R) (hno : ∀ a ∈ M, c a ∉ boundaryStratumIdeal R x Set.univ) (S : Set (Fin r))
include hx hcolon hM hc hno

theorem sum_filter_restrictExponent_not_mem_boundaryStratumIdeal (β : Fin r → ℕ) (a₀ : Fin r → ℕ) (ha₀ : a₀ ∈ M) (hβ : restrictExponent S a₀ = β) :
    ∑ a ∈ M.filter (fun a => restrictExponent S a = β), monomial x (a - β) * c a ∉ boundaryStratumIdeal R x S := by
  intro hh
  set F₂ : Set (Fin r → ℕ) := {b | (∃ i ∈ S, 0 < b i) ∨ ∃ a ∈ M, restrictExponent S a = β ∧ a ≠ a₀ ∧ a - β ≤ b} with hF₂
  have hup : IsUpperSet F₂ := by
    rintro b (⟨i, hi, hb⟩ | ⟨a, ha, h1, h2, h3⟩) b' hbb'
    · exact Or.inl ⟨i, hi, lt_of_lt_of_le hb (hbb' i)⟩
    · exact Or.inr ⟨a, ha, h1, h2, h3.trans hbb'⟩
  have hmemF : ∀ b ∈ F₂, monomial x b ∈ monomialIdeal R x F₂ := fun b hb => monomial_mem_monomialIdeal hb
  have hbd : boundaryStratumIdeal R x S ⊆ monomialIdeal R x F₂ := by
    refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [← monomial_single x i]
    exact hmemF _ (Or.inl ⟨i, hi, by simp⟩)
  have hsplit := Finset.add_sum_erase (M.filter (fun a => restrictExponent S a = β))
    (fun a => monomial x (a - β) * c a) (Finset.mem_filter.2 ⟨ha₀, hβ⟩)
  have hrest : ∑ a ∈ (M.filter (fun a => restrictExponent S a = β)).erase a₀, monomial x (a - β) * c a ∈ monomialIdeal R x F₂ := by
    refine sum_mem fun a ha => ?_
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.1 ha
    obtain ⟨haM, hpa⟩ := Finset.mem_filter.1 ha'
    rw [mul_comm]
    exact mul_mem_spanIn (hc a) (hmemF _ (Or.inr ⟨a, haM, hpa, hne, le_rfl⟩))
  have hterm : monomial x (a₀ - β) * c a₀ ∈ monomialIdeal R x F₂ := by
    have := (monomialIdeal R x F₂ |> fun _ => (span R _).sub_mem (hbd hh) hrest)
    rw [← hsplit, add_sub_cancel_right] at this
    exact this
  have hcol : c a₀ ∈ monomialIdeal R x {b | b + (a₀ - β) ∈ F₂} := by
    rw [← hcolon F₂ _ hup]; exact ⟨hc a₀, hterm⟩
  apply hno a₀ ha₀
  refine monomialIdeal_subset_spanIn (fun b hb => ?_) hcol
  have hb0 : ∃ i, 0 < b i := by
    by_contra hall
    push Not at hall
    have hb : b = 0 := funext fun i => Nat.le_zero.1 (hall i)
    subst hb
    have hb' : (0 : Fin r → ℕ) + (a₀ - β) ∈ F₂ := hb
    rw [zero_add, hF₂] at hb'
    rcases hb' with ⟨i, hi, hpos⟩ | ⟨a, haM, hpa, hne, hle⟩
    · have h3 : (a₀ - β) i = 0 := by rw [← hβ]; simp [restrictExponent, hi]
      rw [h3] at hpos; exact absurd hpos (lt_irrefl 0)
    · apply hne
      have hMa : a ∈ minimalElements E := by rw [← hM]; exact haM
      have hMa₀ : a₀ ∈ minimalElements E := by rw [← hM]; exact ha₀
      refine eq_of_le_of_mem_minimalElements hMa hMa₀ fun i => ?_
      have h1 := hle i
      simp only [Pi.sub_apply] at h1
      by_cases hi : i ∈ S
      · have e1 : restrictExponent S a i = a i := by simp [restrictExponent, hi]
        have e2 : restrictExponent S a₀ i = a₀ i := by simp [restrictExponent, hi]
        rw [hpa] at e1; rw [hβ] at e2
        have : a i ≤ a₀ i := by omega
        exact this
      · have e1 : restrictExponent S a i = 0 := by simp [restrictExponent, hi]
        rw [hpa] at e1
        have : a i ≤ a₀ i := by omega
        exact this
  obtain ⟨i, hi⟩ := hb0
  exact monomial_mem_boundaryStratumIdeal (S := Set.univ) hx (Set.mem_univ i) hi

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
