import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPointCoordinates

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem heightForm_eq_level_of_mem_points {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {a : RatVec (r i)}
    (ha : a ∈ D.s.A i) : D.X.l i a = D.s.c := (hD.st.mem i a ha).2.2

theorem level_pos {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) : (0 : ℚ) < D.s.c := by
  have := hD.st.cpos
  exact_mod_cast this

theorem mem_cellCone_of_mem_finiteCone_simplex {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ : Finset (RatVec (r i))} (hρ : D.s.IsSimplex i ρ) {p : RatVec (r i)} (hp : p ∈ finiteCone ρ) : p ∈ D.X.cellCone i := by
  rw [← hD.st.gen i]
  exact finiteCone_mono_of_subset_finset hρ.1 hp

theorem not_marks_singleton {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {a : RatVec (r i)}
    (ha : a ∈ D.s.A i) : ¬ Marks D.M i {a} := by
  rintro ⟨q, hqM, θ, hθ, hq⟩
  obtain ⟨⟨-, k, hk⟩, -, hq0⟩ := hD.mark.mem i q hqM
  rw [sum_singleton] at hq
  have hl : D.X.l i q = θ a * D.s.c := by rw [hq, map_smul, smul_eq_mul, heightForm_eq_level_of_mem_points hD ha]
  have hc := level_pos hD
  have hθk : θ a = k := by
    rw [hl] at hk
    have : (θ a - k) * D.s.c = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have h1 : (k : ℚ) < 1 := hθk ▸ (hθ a).2
  have h2 : (0 : ℚ) ≤ k := hθk ▸ (hθ a).1
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : 0 ≤ k := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  apply hq0
  rw [hq, hθk, hk0]
  simp

theorem smul_vertex_mem_refinedPoints (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ : Finset (RatVec (r i))} (hρ : D.s.IsSimplex i ρ) {a : RatVec (r i)} (ha : a ∈ ρ) :
    (D.e : ℚ) • a ∈ D.A' i := by
  have haA : a ∈ D.s.A i := hρ.1 ha
  have hsT : D.s.IsSimplex i {a} := by
    obtain ⟨-, m, hm, hS⟩ := hρ
    refine ⟨singleton_subset_iff.2 haA, m, hm, fun b hb => ?_⟩
    rw [mem_singleton] at hb
    exact hS b (hb ▸ ha)
  have he : (0 : ℚ) ≤ D.e := by positivity
  have hpc : (D.e : ℚ) • a ∈ finiteCone {a} := smul_mem_finiteCone_of_nonneg he (mem_finiteCone_of_mem_finset (mem_singleton_self a))
  obtain ⟨-, -, hxfree, -, -, hyoff, hrep⟩ := hMarkedPointDecompOnSimplex n r D hD i {a} hsT _ hpc
  have hx : D.markedCoeff i ((D.e : ℚ) • a) = 0 := hxfree (not_marks_singleton hD haA)
  rw [hx, zero_smul, zero_add, sum_singleton] at hrep
  have ha0 : a ≠ 0 := by
    intro h
    have := heightForm_eq_level_of_mem_points hD haA
    rw [h, map_zero] at this
    linarith [level_pos hD]
  have hya : D.residualCoeff i ((D.e : ℚ) • a) a = D.e := by
    have : ((D.e : ℚ) - D.residualCoeff i ((D.e : ℚ) • a) a) • a = 0 := by rw [sub_smul, ← hrep, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h ha0
  refine (hD.pts i _).2 ⟨mem_cellCone_of_mem_finiteCone_simplex hD hsT hpc, ?_, ⟨0, by rw [hx]; simp⟩, fun b => ?_⟩
  · rw [map_smul, smul_eq_mul, heightForm_eq_level_of_mem_points hD haA]
  · by_cases hb : b = a
    · subst hb
      exact ⟨D.e, by rw [hya]; simp⟩
    · exact ⟨0, by rw [hyoff b (by simpa using hb)]; simp⟩

theorem exists_coeffs_of_mem_finiteCone_insert {r : ℕ} {μ : RatVec r} {R : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ finiteCone (insert μ R)) :
    ∃ (ξ : ℚ) (η : RatVec r → ℚ), 0 ≤ ξ ∧ (∀ a, 0 ≤ η a) ∧ p = ξ • μ + ∑ a ∈ R, η a • a := by
  classical
  obtain ⟨c, hc, hpe⟩ := hp
  by_cases hμ : μ ∈ R
  · rw [insert_eq_of_mem hμ] at hpe
    exact ⟨0, c, le_refl _, hc, by rw [hpe]; simp⟩
  · rw [sum_insert hμ] at hpe
    exact ⟨c μ, c, hc μ, hc, hpe⟩

end Desingularization.SemistableReduction.RationalConeComplexes
