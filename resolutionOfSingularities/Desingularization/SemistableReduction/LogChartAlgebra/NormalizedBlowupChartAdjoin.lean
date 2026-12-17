import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupDomination
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem normalizedBlowupChart_eq_normalize_adjoin_laurentMonomial {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → Fin C.r → ℤ)
    (haf : ∀ t ∈ T0, af t ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn R (t / laurentMonomial C.e (af t))) :
    ∃ (q : ℕ → Fin C.r → ℤ) (n : ℕ), (∀ i, q i ∈ C.Q) ∧ normalizedBlowupChart R T0 s =
      Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
  classical
  set tl : List K := hf.toFinset.toList with htl
  let l : List K := s :: tl
  let q : ℕ → Fin C.r → ℤ := fun i => af (l.getD i s)
  have hl : ∀ i, l.getD i s ∈ T0 := by
    intro i
    rcases i with _ | i
    · simpa [l] using hs
    · show tl.getD i s ∈ T0
      by_cases hi : i < tl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hm : tl[i] ∈ tl := List.getElem_mem hi
        exact (Set.Finite.mem_toFinset hf).1 (Finset.mem_toList.1 hm)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hs
  have hq0 : q 0 = af s := by simp [q, l]
  have hne : ∀ t ∈ T0, t ≠ 0 := fun t ht h0 => (haf t ht).2.2.1 (by rw [h0, zero_div])
  refine ⟨q, l.length, fun i => (haf _ (hl i)).1, ?_⟩
  unfold normalizedBlowupChart
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have htm : t ∈ tl := by rw [htl]; simpa using ht
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htm
      have hgi : l.getD (i + 1) s = t := by
        show tl.getD i s = t
        rw [List.getD_eq_getElem _ _ hi, hti]
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : t / s = (t / laurentMonomial C.e (af t)) * (s / laurentMonomial C.e (af s))⁻¹ * laurentMonomial C.e (q (i + 1) - q 0) := by
        rw [laurentMonomial_sub, hq0]
        simp only [q, hgi]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl ut.1)) (Algebra.subset_adjoin (Or.inl us.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨i + 1, ?_, rfl⟩))
      show i + 1 ≤ tl.length + 1
      omega
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have ht := hl i
      set t := l.getD i s with ht'
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : laurentMonomial C.e (q i - q 0) = (t / s) * (s / laurentMonomial C.e (af s)) * (t / laurentMonomial C.e (af t))⁻¹ := by
        rw [laurentMonomial_sub, hq0]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        show laurentMonomial C.e (af t) / laurentMonomial C.e (af s) = _
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
        (Algebra.subset_adjoin (Or.inl us.1))) (Algebra.subset_adjoin (Or.inl ut.2.2))

end NormalizedBlowupCharts
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
