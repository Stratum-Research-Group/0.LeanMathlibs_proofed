import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PairingErrorTerm
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma lt_rpow_of_lt {x C τ : ℝ} (hτ : 0 < τ) (h : Real.exp (-C * τ) < x) :
    Real.exp (-C) < x ^ (1 / τ) := by
  have h0 : 0 ≤ Real.exp (-C * τ) := (Real.exp_pos _).le
  have key := Real.rpow_lt_rpow h0 h (by positivity : 0 < 1 / τ)
  rwa [← Real.exp_mul, mul_assoc, mul_one_div_cancel hτ.ne', mul_one] at key

theorem exists_admissible_set {ι : Type} [Finite ι] {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n)
    (e : ι → ∀ n, EmbeddingPair M K1 → ℝ)
    (hT : ∀ P : ℕ → EmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0))
    (C : ℝ) : {n | ∀ Q : EmbeddingPair M K1, ∀ i, e i n Q ≤ Real.exp (-C * t n)} ∈ U := by
  classical
  set S := {n | ∀ Q : EmbeddingPair M K1, ∀ i, e i n Q ≤ Real.exp (-C * t n)} with hSdef
  by_contra hS
  rcases isEmpty_or_nonempty ι with hι | hι
  · apply hS
    have hall : S = Set.univ := by
      ext n
      simp only [hSdef, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro Q i
      exact isEmptyElim i
    rw [hall]
    exact Filter.univ_mem
  have hSc : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.2 hS
  have hbad : ∀ n, n ∉ S → ∃ Q : EmbeddingPair M K1, ∃ i, Real.exp (-C * t n) < e i n Q := by
    intro n hn
    simp only [hSdef, Set.mem_setOf_eq, not_forall, not_le] at hn
    exact hn
  let P : ℕ → EmbeddingPair M K1 := fun n =>
    if h : n ∈ S then EmbeddingPair.trivial K1 else (hbad n h).choose
  obtain ⟨i, hi⟩ := exists_of_ultrametric U (fun n i => n ∈ S ∨ Real.exp (-C * t n) < e i n (P n))
    (fun n => by
      by_cases h : n ∈ S
      · obtain ⟨i⟩ := hι
        exact ⟨i, Or.inl h⟩
      · obtain ⟨i, hi⟩ := (hbad n h).choose_spec
        refine ⟨i, Or.inr ?_⟩
        simp only [P, dif_neg h]
        exact hi)
  have hU : {n | Real.exp (-C * t n) < e i n (P n)} ∈ U := by
    filter_upwards [hi, hSc] with n h1 h2
    exact h1.resolve_left h2
  have hev := (tendsto_order.1 (hT P i)).2 _ (Real.exp_pos (-C))
  obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and hev hU).exists
  exact absurd (lt_rpow_of_lt (htpos n) h2) (not_lt.2 h1.le)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
