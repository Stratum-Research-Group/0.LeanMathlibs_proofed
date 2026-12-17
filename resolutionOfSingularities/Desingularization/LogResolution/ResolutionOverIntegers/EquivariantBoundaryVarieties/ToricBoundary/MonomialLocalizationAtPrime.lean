import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_notMem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have hb0 : b = 0 := Subtype.ext h
  rw [hb0]
  exact p.zero_mem

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = (a : K) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  constructor
  · intro hx
    unfold localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap k A c, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_add_div _ _ (coe_ne_zero_of_notMem hb) (coe_ne_zero_of_notMem hb')]
      push_cast; ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_mul_div_comm]; push_cast; rfl
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (localizationAt A p).mul_mem (le_localizationAt A p a.2) (inv_mem_localizationAt b hb)

def primeOverNonprimeFractions (A : Subalgebra k K) (P : Ideal A) : Set K := {x | ∃ a b : A, a ∈ P ∧ b ∉ P ∧ x = (a : K) / b}

theorem nonUnitsIn_subset_primeOverNonprimeFractions {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) : nonUnitsIn (localizationAt A P) ⊆ primeOverNonprimeFractions A P := by
  rintro x ⟨hx, hnu⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ P
  · exact ⟨a, b, ha, hb, rfl⟩
  · exfalso
    apply hnu
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_notMem ha) (coe_ne_zero_of_notMem hb), ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩

theorem spanIn_subset_primeOverNonprimeFractions {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) {S : Set K} (hS : S ⊆ primeOverNonprimeFractions A P) :
    spanIn (localizationAt A P) S ⊆ primeOverNonprimeFractions A P := by
  have h1 : (1 : A) ∉ P := fun h => hp.ne_top ((Ideal.eq_top_iff_one P).2 h)
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨0, 1, P.zero_mem, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨a', b', ha', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha'),
      fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_notMem hb) (coe_ne_zero_of_notMem hb')]
    push_cast; ring
  | smul c x _ hx =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨c1, c2, hc2, hc⟩ := (mem_localizationAt_iff hp).1 c.2
    refine ⟨c1 * a, c2 * b, P.mul_mem_left _ ha, fun h => (hp.mem_or_mem h).elim hc2 hb, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, hc, div_mul_div_comm]; push_cast; rfl

theorem one_notMem_primeOverNonprimeFractions {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) : (1 : K) ∉ primeOverNonprimeFractions A P := by
  rintro ⟨a, b, ha, hb, h⟩
  have hb0 := coe_ne_zero_of_notMem hb
  rw [eq_div_iff hb0, one_mul] at h
  have hba : b = a := Subtype.ext h
  exact hb (hba ▸ ha)

theorem one_notMem_nonunitMonomialIdeal_localizationAt {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) {n : ℕ} (e : Fin n → Kˣ)
    (Q : AddSubmonoid (Fin n → ℤ)) : (1 : K) ∉ nonunitMonomialIdeal (localizationAt A P) e Q := by
  intro h
  refine one_notMem_primeOverNonprimeFractions hp (spanIn_subset_primeOverNonprimeFractions hp ?_ h)
  rintro _ ⟨q, _, rfl, hq⟩
  exact nonUnitsIn_subset_primeOverNonprimeFractions hp hq
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
