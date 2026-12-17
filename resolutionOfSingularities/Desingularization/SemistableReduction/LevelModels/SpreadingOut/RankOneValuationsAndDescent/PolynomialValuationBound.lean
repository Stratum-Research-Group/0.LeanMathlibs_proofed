import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem aeval_mem_of_valuation_coeff_le_one {s : ℕ} (W : Fin s → K) (E : Subalgebra g.vE.integer K) (hWE : ∀ l, W l ∈ E)
    (Q : MvPolynomial (Fin s) g.Eb) (hQ : ∀ d, g.vE (Q.coeff d) ≤ 1) : MvPolynomial.aeval W Q ∈ E := by
  have hr : Q ∈ Set.range (MvPolynomial.map (algebraMap g.vE.integer g.Eb)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact ⟨⟨Q.coeff d, hQ d⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hr
  rw [MvPolynomial.aeval_map_algebraMap]
  have h1 : MvPolynomial.aeval W P ∈ Algebra.adjoin g.vE.integer (Set.range W) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hWE l)) h1

theorem exists_aeval_eq_mul_of_valuation_lt_one (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {s : ℕ} (W : Fin s → K)
    (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) (E : Subalgebra g.vE.integer K) (hWE : ∀ l, W l ∈ E)
    (P : MvPolynomial (Fin s) g.vE.integer) (hlt : w (MvPolynomial.aeval W P) < 1) :
    ∃ c : g.Eb, g.vE c < 1 ∧ ∃ e ∈ E, MvPolynomial.aeval W P = algebraMap g.Eb K c * e := by
  classical
  by_cases hP : P = 0
  · exact ⟨0, by simp, 0, E.zero_mem, by simp [hP]⟩
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hP
  obtain ⟨d₀, hd₀, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => g.vE ((P.coeff d : g.vE.integer) : g.Eb)) hne
  set c : g.Eb := ((P.coeff d₀ : g.vE.integer) : g.Eb) with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply MvPolynomial.mem_support_iff.1 hd₀
    exact Subtype.ext h
  have hvc : 0 < g.vE c := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).2 hc0
  set Q : MvPolynomial (Fin s) g.Eb := MvPolynomial.map (algebraMap g.vE.integer g.Eb) P with hQ
  set Q' : MvPolynomial (Fin s) g.Eb := MvPolynomial.C c⁻¹ * Q with hQ'
  have hcoef : ∀ d, Q'.coeff d = c⁻¹ * ((P.coeff d : g.vE.integer) : g.Eb) := by
    intro d
    rw [hQ', MvPolynomial.coeff_C_mul, hQ, MvPolynomial.coeff_map]
    rfl
  have hle : ∀ d, g.vE (Q'.coeff d) ≤ 1 := by
    intro d
    rw [hcoef, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ hvc, mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  have h1 : ∃ d, g.vE (Q'.coeff d) = 1 :=
    ⟨d₀, by rw [hcoef, ← hc, inv_mul_cancel₀ hc0, map_one]⟩
  have hv1 := hW Q' hle h1
  have hQQ : Q = MvPolynomial.C c * Q' := by
    rw [hQ', ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, MvPolynomial.C_1, one_mul]
  have heq : MvPolynomial.aeval W P = algebraMap g.Eb K c * MvPolynomial.aeval W Q' := by
    rw [← MvPolynomial.aeval_map_algebraMap g.Eb, ← hQ, hQQ, map_mul, MvPolynomial.aeval_C]
  refine ⟨c, ?_, MvPolynomial.aeval W Q', aeval_mem_of_valuation_coeff_le_one W E hWE Q' hle, heq⟩
  rw [heq, map_mul, hv1, mul_one, hw] at hlt
  exact hlt

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
