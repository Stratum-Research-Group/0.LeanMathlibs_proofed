import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LeadingMonomial
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma eval_eq (G : MvPolynomial (Fin U.M) U.O) :
    MvPolynomial.eval₂ U.jO (fun a => U.jA (variableInAlgebra U a)) G =
      ∑ β ∈ G.support, U.jO (G.coeff β) * U.jA (variableMod U β) := by
  rw [eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [variableMod, Finsupp.prod, _root_.map_prod]
  simp_rw [_root_.map_pow]

lemma degree_lt_iff {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (residue U.K') (fun i => maximalIdealQuotient U (e i))) (d : ι → U.O) :
    ‖∑ i, U.jO (d i) * U.jA (variableMod U (e i))‖ < 1 ↔ ∀ i, supNorm (d i : series j P) < 1 := by
  classical
  set n := Fintype.card ι
  set eqv := Fintype.equivFin ι
  have horth : ∀ c : Fin n → P, (∀ t, c t ∈ U.K') →
      ∀ t, ‖c t‖ ≤ ‖∑ t, c t * ((fun t => variableMod U (e (eqv.symm t))) t : P)‖ := by
    intro c hc t
    have h1 := orthonormal U e hli (fun i => ⟨c (eqv i), hc _⟩) (eqv.symm t)
    simp only [Equiv.apply_symm_apply] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [← Equiv.sum_comp eqv (fun t => c t * (variableMod U (e (eqv.symm t)) : P))]
    simp
  have key := U.orthO n (fun t => variableMod U (e (eqv.symm t))) (fun t => norm_algebraMonomial U _) horth
    (fun t => d (eqv.symm t))
  have hsum : ∑ t, U.jO (d (eqv.symm t)) * U.jA (variableMod U (e (eqv.symm t))) =
      ∑ i, U.jO (d i) * U.jA (variableMod U (e i)) :=
    Equiv.sum_comp eqv.symm (fun i => U.jO (d i) * U.jA (variableMod U (e i)))
  rw [hsum] at key
  constructor
  · intro h i
    have h2 := (key _ (norm_nonneg _)).1 le_rfl (eqv i)
    simp only [Equiv.symm_apply_apply] at h2
    exact h2.trans_lt h
  · intro h
    by_cases hne : Nonempty ι
    · obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => supNorm (d i : series j P)
      have h3 := (key _ (supNorm_nonneg _)).2 fun t => hi₁ _
      exact h3.trans_lt (h i₁)
    · rw [not_nonempty_iff] at hne
      simp

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
