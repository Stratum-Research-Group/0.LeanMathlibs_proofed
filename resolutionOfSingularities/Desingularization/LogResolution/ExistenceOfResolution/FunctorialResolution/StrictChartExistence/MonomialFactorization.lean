import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.MonomialFactorization
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.prod_pow_single {R : Type*} [CommMonoid R] {m : ℕ} (y : Fin m → R) (i : Fin m) :
    ∏ j, y j ^ (Pi.single i 1 : Fin m → ℕ) j = y i := by
  classical
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.eq_unit_mul_prod_pow {R : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R] {m : ℕ} (y : Fin m → R)
    (T : Set (Fin m)) (hy : ∀ i, (Ideal.span {y i}).IsPrime) (hy0 : ∀ i, y i ≠ 0) (g : R) (hg : g ≠ 0)
    (H : ∀ P : Ideal R, P.IsPrime → g ∈ P → ∃ i ∈ T, y i ∈ P) :
    ∃ (u : Rˣ) (α : Fin m → ℕ), (∀ i ∉ T, α i = 0) ∧ g = u * ∏ i, y i ^ α i := by
  classical
  revert hg H
  refine (InvImage.wf (fun a : R => Ideal.span {a}) (wellFounded_gt (α := Ideal R))).induction
    (C := fun g => g ≠ 0 → (∀ P : Ideal R, P.IsPrime → g ∈ P → ∃ i ∈ T, y i ∈ P) →
      ∃ (u : Rˣ) (α : Fin m → ℕ), (∀ i ∉ T, α i = 0) ∧ g = u * ∏ i, y i ^ α i) g ?_
  intro g ih hg H
  by_cases hu : IsUnit g
  · exact ⟨hu.unit, 0, fun _ _ => rfl, by simp⟩
  have hne : Ideal.span {g} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp : P.IsPrime := hP.isPrime
  have hgP : g ∈ P := hP.1.2 (Ideal.mem_span_singleton_self g)
  obtain ⟨i, hiT, hiP⟩ := H P hPp hgP
  have hP1 : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have := hy i
  have h1 : 1 ≤ (Ideal.span {y i}).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hy0 i))
  have hle : Ideal.span {y i} ≤ P := by rwa [Ideal.span_singleton_le_iff_mem]
  have heq : Ideal.span {y i} = P := Ideal.eq_of_le_of_height_le (h := hle) (h_height := hP1.trans h1)
  have hgy : g ∈ Ideal.span {y i} := heq ▸ hgP
  obtain ⟨g1, hg1⟩ := Ideal.mem_span_singleton'.1 hgy
  have hg10 : g1 ≠ 0 := by rintro rfl; exact hg (by simp [← hg1])
  have hlt : Ideal.span {g} < Ideal.span {g1} := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [Ideal.span_singleton_le_span_singleton, ← hg1]; exact dvd_mul_right _ _
    · intro he
      have : g1 ∈ Ideal.span {g} := he ▸ Ideal.mem_span_singleton_self g1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
      have : (c * y i) * g1 = 1 * g1 := by
        calc (c * y i) * g1 = c * (g1 * y i) := by ring
          _ = g1 := by rw [hg1, hc]
          _ = 1 * g1 := (one_mul _).symm
      have h1' : c * y i = 1 := mul_right_cancel₀ hg10 this
      exact (hy i).ne_top (Ideal.span_singleton_eq_top.2 (IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact h1')))
  obtain ⟨u, β, hβT, hβ⟩ := ih g1 hlt hg10 (fun Q hQ hg1Q => H Q hQ (by rw [← hg1]; exact Q.mul_mem_right _ hg1Q))
  refine ⟨u, β + Pi.single i 1, fun j hj => ?_, ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hiT)
    simp [hβT j hj, Pi.single_eq_of_ne this]
  · rw [← hg1, hβ]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.prod_pow_single]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.MonomialFactorization
