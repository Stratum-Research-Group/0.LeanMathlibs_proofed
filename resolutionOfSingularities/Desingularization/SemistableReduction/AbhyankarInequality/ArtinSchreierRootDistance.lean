import Desingularization.SemistableReduction.AbhyankarInequality.ReducedPolynomialAtCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ArtinSchreierRoot
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

theorem exists_artinSchreier_root_of_isAlgClosed (p : ℕ) [Fact p.Prime] (C : IntermediateField k Ω) (hC : IsAlgClosed C) {δ : Ω}
    (hδ : δ ∈ C) : ∃ d ∈ C, d ^ p - d = δ := by
  have hp := (Fact.out : p.Prime)
  have hdeg : (X ^ p - X - Polynomial.C (⟨δ, hδ⟩ : C) : C[X]).natDegree = p := by
    rw [natDegree_sub_C, Polynomial.natDegree_X_pow_sub_X hp.one_lt]
  have hd : (X ^ p - X - Polynomial.C (⟨δ, hδ⟩ : C) : C[X]).degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.1 (by rw [hdeg]; exact hp.pos)).ne'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨d, d.2, ?_⟩
  have e := congrArg (fun x : C => (x : Ω)) hd
  simp at e
  rw [sub_eq_zero] at e
  exact e

theorem one_lt_and_valuation_pow_eq_of_one_lt_pow_sub_self (p : ℕ) [Fact p.Prime] {x : Ω} (h : 1 < w (x ^ p - x)) :
    1 < w x ∧ w x ^ p = w (x ^ p - x) := by
  have hp := (Fact.out : p.Prime)
  have hx : 1 < w x := by
    by_contra hx
    push Not at hx
    have : w (x ^ p - x) ≤ 1 :=
      (w.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hx)
    exact absurd h (not_lt.2 this)
  refine ⟨hx, ?_⟩
  have hlt : w x < w (x ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ hx hp.one_lt
  rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]

theorem infDist_pos_and_ne_of_artinSchreier (p : ℕ) [Fact p.Prime] [CharP Ω p] (C : IntermediateField k Ω) (hC : IsAlgClosed C)
    (y' Sv : Ω) (hS : y' ^ p - y' = Sv) (hgt1 : ∀ d ∈ C, 1 < w (Sv - d))
    (hdesc : ∀ d ∈ C, ∃ δ ∈ C, w (Sv - δ) < w (Sv - d)) :
    0 < LocalMonomialization.infDist w y' C ∧ ∀ d ∈ C, w (y' - d) ≠ LocalMonomialization.infDist w y' C := by
  have hp := (Fact.out : p.Prime)
  have key : ∀ d ∈ C, 1 < w (y' - d) ∧ w (y' - d) ^ p = w (Sv - (d ^ p - d)) := by
    intro d hd
    have e : (y' - d) ^ p - (y' - d) = Sv - (d ^ p - d) := by
      rw [sub_pow_char, ← hS]
      ring
    rw [← e]
    refine one_lt_and_valuation_pow_eq_of_one_lt_pow_sub_self w p ?_
    rw [e]
    exact hgt1 _ (C.sub_mem (pow_mem hd p) hd)
  refine ⟨lt_of_lt_of_le one_pos (HenselizationClosureDistance.le_infDist w y' C fun d hd => (key d hd).1.le),
    fun d hd => ?_⟩
  obtain ⟨δ, hδC, hδ⟩ := hdesc _ (C.sub_mem (pow_mem hd p) hd)
  obtain ⟨d', hd'C, hd'⟩ := exists_artinSchreier_root_of_isAlgClosed p C hC hδC
  have h1 : w (y' - d') ^ p < w (y' - d) ^ p := by
    rw [(key d' hd'C).2, (key d hd).2, hd']
    exact hδ
  have h2 : w (y' - d') < w (y' - d) := lt_of_pow_lt_pow_left₀ p zero_le h1
  exact (lt_of_le_of_lt (HenselizationClosureDistance.infDist_le_valuation_sub w y' C hd'C) h2).ne'

end Desingularization.SemistableReduction.ImmediateExtensions.ArtinSchreierRoot
