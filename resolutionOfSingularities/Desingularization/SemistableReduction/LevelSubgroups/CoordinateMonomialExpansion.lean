import Desingularization.SemistableReduction.LevelSubgroups.LinearExtension
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma eval₂_eq_sum_coordMonomialAffine (G : MvPolynomial (Fin U.M) U.O) :
    MvPolynomial.eval₂ U.jO (fun a => U.jA (coordAffine U a)) G =
      ∑ β ∈ G.support, U.jO (G.coeff β) * U.jA (coordMonomialAffine U β) := by
  rw [eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coordMonomialAffine, Finsupp.prod, map_prod]
  simp_rw [map_pow]

lemma norm_sum_lt_one_iff {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i))) (d : ι → U.O) :
    ‖∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i))‖ < 1 ↔ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
  classical
  set n := Fintype.card ι
  set eqv := Fintype.equivFin ι
  have horth : ∀ c : Fin n → P, (∀ t, c t ∈ U.K') →
      ∀ t, ‖c t‖ ≤ ‖∑ t, c t * ((fun t => coordMonomialAffine U (e (eqv.symm t))) t : P)‖ := by
    intro c hc t
    have := norm_le_norm_sum_mul_coordMonomialAffine U e hli (fun i => ⟨c (eqv i), hc _⟩) (eqv.symm t)
    simp only [Equiv.apply_symm_apply] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← Equiv.sum_comp eqv (fun t => c t * (coordMonomialAffine U (e (eqv.symm t)) : P))]
    simp
  have key := U.orthO n (fun t => coordMonomialAffine U (e (eqv.symm t))) (fun t => norm_coordMonomialAffine_le_one U _) horth
    (fun t => d (eqv.symm t))
  have hsum : ∑ t, U.jO (d (eqv.symm t)) * U.jA (coordMonomialAffine U (e (eqv.symm t))) =
      ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) :=
    Equiv.sum_comp eqv.symm (fun i => U.jO (d i) * U.jA (coordMonomialAffine U (e i)))
  rw [hsum] at key
  constructor
  · intro h i
    have := (key _ (norm_nonneg _)).1 le_rfl (eqv i)
    simp only [Equiv.symm_apply_apply] at this
    exact this.trans_lt h
  · intro h
    by_cases hne : Nonempty ι
    · obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      have := (key _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => hi₁ _
      exact this.trans_lt (h i₁)
    · rw [not_nonempty_iff] at hne
      simp

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
