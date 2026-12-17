import Desingularization.SemistableReduction.LevelSubgroups.MatrixLinearSubstitution
import Desingularization.SemistableReduction.LevelSubgroups.LiftsModuloIdeal
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}

structure ActionLiftHypotheses (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (CC : Subring P) (Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) (F : WeightEchelonBasis I Cb)
    (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) : Prop where
  hI : DescribesIdeal K' x I
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
    ∃ y ∈ CC, ‖evalCoeffField K' x G - y‖ < 1
  cl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, IsLiftModIdeal K' x I z W
  stab : StabilizesSpan Polynomial.C F.boundedRelations γ
  one : IsOneParameterSubgroup γ
  ne1 : γ ≠ 1

variable {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftHypotheses K' x I CC Cb F γ)
include H

lemma ActionLiftHypotheses.aeval_basis_mem (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : aeval F.y Q ∈ Cb := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Cb.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact Cb.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact Cb.mul_mem hp (F.mem i)

lemma ActionLiftHypotheses.exists_aeval_of_norm_le_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'), IsLiftModIdeal K' x I z (aeval F.y Q) := by
  obtain ⟨W, hW, hR⟩ := H.cl z z.2 hz
  obtain ⟨Q, hQ⟩ := F.gen W hW
  exact ⟨Q, hR.of_sub_mem H.hI (by rw [← neg_sub]; exact I.neg_mem hQ)⟩

lemma ActionLiftHypotheses.exists_lift_aeval (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ y : CC, IsLiftModIdeal K' x I y (aeval F.y Q) := by
  obtain ⟨G, hG, y, hy, hlt⟩ := (H.Cb_eq _).1 (H.aeval_basis_mem Q)
  exact ⟨⟨y, hy⟩, IsLiftModIdeal.of_reduction_of_norm_sub_lt_one H.hI hG hlt⟩

open Classical in
noncomputable def ActionLiftHypotheses.reductionPolynomial (z : CC) : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') :=
  if h : ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_aeval_of_norm_le_one z h) else 0

open Classical in
noncomputable def ActionLiftHypotheses.liftedCoeff (m : ℕ) (z : CC) : CC :=
  if m = 0 then z else
    if ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_lift_aeval ((matrixLinearSubstitution γ (H.reductionPolynomial z)).coeff m)) else 0

lemma ActionLiftHypotheses.aeval_coeff_sub_mem (Q Q' : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) (h : aeval F.y Q - aeval F.y Q' ∈ I) (m : ℕ) :
    aeval F.y ((matrixLinearSubstitution γ Q).coeff m) - aeval F.y ((matrixLinearSubstitution γ Q').coeff m) ∈ I := by
  have h1 : Q - Q' ∈ Ideal.span F.boundedRelations := F.rel _ (by rwa [map_sub])
  have h2 := coeff_matrixLinearSubstitution_mem_span_ideal γ F.boundedRelations H.stab _ h1 m
  have h3 : Ideal.span F.boundedRelations ≤ I.comap (aeval F.y).toRingHom :=
    Ideal.span_le.2 fun Q hQ => hQ.2
  have := h3 h2
  simpa [map_sub, Polynomial.coeff_sub] using this

lemma ActionLiftHypotheses.isLiftModIdeal_liftedCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) : IsLiftModIdeal K' x I (H.liftedCoeff m z) (aeval F.y ((matrixLinearSubstitution γ Q).coeff m)) := by
  have hQz : IsLiftModIdeal K' x I z (aeval F.y (H.reductionPolynomial z)) := by
    rw [ActionLiftHypotheses.reductionPolynomial, dif_pos hz]; exact Classical.choose_spec (H.exists_aeval_of_norm_le_one z hz)
  by_cases hm : m = 0
  · subst hm
    rw [ActionLiftHypotheses.liftedCoeff, if_pos rfl, matrixLinearSubstitution_coeff_zero γ H.one.1]; exact hQ
  · rw [ActionLiftHypotheses.liftedCoeff, if_neg hm, if_pos hz]
    refine (Classical.choose_spec (H.exists_lift_aeval ((matrixLinearSubstitution γ (H.reductionPolynomial z)).coeff m))).of_sub_mem H.hI ?_
    exact H.aeval_coeff_sub_mem Q (H.reductionPolynomial z) (hQ.sub_mem H.hI hQz) m
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftHypotheses K' x I CC Cb F γ)
include H

lemma ActionLiftHypotheses.norm_liftedCoeff_lt_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) (hW : aeval F.y ((matrixLinearSubstitution γ Q).coeff m) ∈ I) :
    ‖(H.liftedCoeff m z : P)‖ < 1 :=
  ((H.isLiftModIdeal_liftedCoeff z hz Q hQ m).mem_iff_norm_lt_one H.hI).1 hW

theorem ActionLiftHypotheses.isLiftOfGaAction (K'' : Subfield P)
    (hbase : ∀ z : CC, (z : P) ∈ K'' → ‖(z : P)‖ ≤ 1 → ∃ c : Desingularization.NonarchimedeanAnalysis.NormResidueField K', IsLiftModIdeal K' x I z (C c)) :
    IsLiftOfGaAction K'' CC H.liftedCoeff where
  le m z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(H.isLiftModIdeal_liftedCoeff z hz Q hQ m).1, fun hlt => H.norm_liftedCoeff_lt_one z hz Q hQ m ?_⟩
    have h0 : aeval F.y Q - aeval F.y (0 : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) ∈ I := by
      rw [map_zero, sub_zero]; exact (hQ.mem_iff_norm_lt_one H.hI).2 hlt
    have := H.aeval_coeff_sub_mem Q 0 h0 m
    simpa using this
  zero z := by simp [ActionLiftHypotheses.liftedCoeff]
  fin z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(matrixLinearSubstitution γ Q).natDegree, fun m hm => H.norm_liftedCoeff_lt_one z hz Q hQ m ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]; exact I.zero_mem
  add m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a + b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_add_le_one ha hb
    have hQab : IsLiftModIdeal K' x I ((a + b : CC) : P) (aeval F.y (Qa + Qb)) := by
      push_cast; rw [map_add]; exact hQa.add H.hI hQb
    have h := ((H.isLiftModIdeal_liftedCoeff _ hab _ hQab m).sub H.hI (H.isLiftModIdeal_liftedCoeff a ha Qa hQa m)).sub H.hI (H.isLiftModIdeal_liftedCoeff b hb Qb hQb m)
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  mul m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a * b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_mul_le_one ha hb
    have hQab : IsLiftModIdeal K' x I ((a * b : CC) : P) (aeval F.y (Qa * Qb)) := by
      push_cast; rw [map_mul]; exact hQa.mul H.hI hQb
    have hs := IsLiftModIdeal.sum H.hI (Finset.range (m + 1)) (w := fun i => (H.liftedCoeff i a : P) * H.liftedCoeff (m - i) b)
      (W := fun i => aeval F.y ((matrixLinearSubstitution γ Qa).coeff i) * aeval F.y ((matrixLinearSubstitution γ Qb).coeff (m - i)))
      fun i _ => (H.isLiftModIdeal_liftedCoeff a ha Qa hQa i).mul H.hI (H.isLiftModIdeal_liftedCoeff b hb Qb hQb (m - i))
    have h := (H.isLiftModIdeal_liftedCoeff _ hab _ hQab m).sub H.hI hs
    rw [map_mul, Polynomial.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  iter l m a ha := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one a ha
    have h1 := H.isLiftModIdeal_liftedCoeff a ha Q hQ m
    have h2 := H.isLiftModIdeal_liftedCoeff _ h1.1 _ h1 l
    have h3 := (IsLiftModIdeal.natCast H.hI ((l + m).choose l)).mul H.hI (H.isLiftModIdeal_liftedCoeff a ha Q hQ (l + m))
    have h := h2.sub H.hI h3
    rw [coeff_matrixLinearSubstitution_coeff H.one, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_natCast,
      ← Nat.choose_symm_add] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  base m z hm hz hz1 := by
    obtain ⟨c, hc⟩ := hbase z hz hz1
    have hc' : IsLiftModIdeal K' x I z (aeval F.y (C c)) := by rwa [aeval_C, MvPolynomial.algebraMap_eq]
    refine H.norm_liftedCoeff_lt_one z hz1 _ hc' m ?_
    rw [matrixLinearSubstitution_C, Polynomial.coeff_C, if_neg hm.ne', map_zero]; exact I.zero_mem
  ne := by
    obtain ⟨n, a, hn, hnot⟩ := exists_aeval_basis_coeff_not_mem_of_ne_one F γ H.one.1 H.ne1
    obtain ⟨z, hz⟩ := H.exists_lift_aeval (X a)
    have h := H.isLiftModIdeal_liftedCoeff z hz.1 _ hz n
    refine ⟨n, z, hn, hz.1, le_antisymm h.1 (not_lt.1 fun hlt => hnot ((h.mem_iff_norm_lt_one H.hI).2 hlt))⟩
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
