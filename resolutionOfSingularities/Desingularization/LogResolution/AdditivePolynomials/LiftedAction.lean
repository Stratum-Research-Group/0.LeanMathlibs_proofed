import Desingularization.LogResolution.AdditivePolynomials.MatrixLinearSubstitution
import Desingularization.LogResolution.AdditivePolynomials.CongruentLift
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}

structure ActionLiftConditions (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (CC : Subring P) (Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) (F : WeightEchelonBasis I Cb)
    (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) : Prop where
  hI : IsReductionKernelIdeal K' x I
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
    ∃ y ∈ CC, ‖evalCoeffField K' x G - y‖ < 1
  cl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, IsCongrLiftModIdeal K' x I z W
  stab : MemUnitriangularStabilizer Polynomial.C F.boundedDegreeRelations γ
  one : IsOneParameterSubgroup γ
  ne1 : γ ≠ 1

variable {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
include H

lemma ActionLiftConditions.aeval_basis_mem (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : aeval F.y Q ∈ Cb := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Cb.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact Cb.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact Cb.mul_mem hp (F.mem i)

lemma ActionLiftConditions.exists_aeval_of_norm_le_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'), IsCongrLiftModIdeal K' x I z (aeval F.y Q) := by
  obtain ⟨W, hW, hR⟩ := H.cl z z.2 hz
  obtain ⟨Q, hQ⟩ := F.gen W hW
  exact ⟨Q, hR.of_sub_mem H.hI (by rw [← neg_sub]; exact I.neg_mem hQ)⟩

lemma ActionLiftConditions.exists_isCongrLiftModIdeal_aeval (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ y : CC, IsCongrLiftModIdeal K' x I y (aeval F.y Q) := by
  obtain ⟨G, hG, y, hy, hlt⟩ := (H.Cb_eq _).1 (H.aeval_basis_mem Q)
  exact ⟨⟨y, hy⟩, IsCongrLiftModIdeal.of_isReduction_of_norm_sub_lt_one H.hI hG hlt⟩

open Classical in
noncomputable def ActionLiftConditions.residuePolynomial (z : CC) : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') :=
  if h : ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_aeval_of_norm_le_one z h) else 0

open Classical in
noncomputable def ActionLiftConditions.liftedActionCoeff (m : ℕ) (z : CC) : CC :=
  if m = 0 then z else
    if ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_isCongrLiftModIdeal_aeval ((linearSubstOfMatrix γ (H.residuePolynomial z)).coeff m)) else 0

lemma ActionLiftConditions.linearSubstOfMatrix_coeff_sub_mem (Q Q' : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) (h : aeval F.y Q - aeval F.y Q' ∈ I) (m : ℕ) :
    aeval F.y ((linearSubstOfMatrix γ Q).coeff m) - aeval F.y ((linearSubstOfMatrix γ Q').coeff m) ∈ I := by
  have h1 : Q - Q' ∈ Ideal.span F.boundedDegreeRelations := F.rel _ (by rwa [map_sub])
  have h2 := linearSubstOfMatrix_coeff_mem_ideal_span γ F.boundedDegreeRelations H.stab _ h1 m
  have h3 : Ideal.span F.boundedDegreeRelations ≤ I.comap (aeval F.y).toRingHom :=
    Ideal.span_le.2 fun Q hQ => hQ.2
  have := h3 h2
  simpa [map_sub, Polynomial.coeff_sub] using this

lemma ActionLiftConditions.isCongrLiftModIdeal_liftedActionCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) : IsCongrLiftModIdeal K' x I (H.liftedActionCoeff m z) (aeval F.y ((linearSubstOfMatrix γ Q).coeff m)) := by
  have hQz : IsCongrLiftModIdeal K' x I z (aeval F.y (H.residuePolynomial z)) := by
    rw [ActionLiftConditions.residuePolynomial, dif_pos hz]; exact Classical.choose_spec (H.exists_aeval_of_norm_le_one z hz)
  by_cases hm : m = 0
  · subst hm
    rw [ActionLiftConditions.liftedActionCoeff, if_pos rfl, linearSubstOfMatrix_coeff_zero γ H.one.1]; exact hQ
  · rw [ActionLiftConditions.liftedActionCoeff, if_neg hm, if_pos hz]
    refine (Classical.choose_spec (H.exists_isCongrLiftModIdeal_aeval ((linearSubstOfMatrix γ (H.residuePolynomial z)).coeff m))).of_sub_mem H.hI ?_
    exact H.linearSubstOfMatrix_coeff_sub_mem Q (H.residuePolynomial z) (hQ.sub_mem H.hI hQz) m
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
include H

lemma ActionLiftConditions.norm_liftedActionCoeff_lt_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) (hW : aeval F.y ((linearSubstOfMatrix γ Q).coeff m) ∈ I) :
    ‖(H.liftedActionCoeff m z : P)‖ < 1 :=
  ((H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).mem_iff_norm_lt_one H.hI).1 hW

theorem ActionLiftConditions.isLiftedGaAction (K'' : Subfield P)
    (hbase : ∀ z : CC, (z : P) ∈ K'' → ‖(z : P)‖ ≤ 1 → ∃ c : Desingularization.NonarchimedeanAnalysis.NormResidueField K', IsCongrLiftModIdeal K' x I z (C c)) :
    IsLiftedGaAction K'' CC H.liftedActionCoeff where
  le m z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).1, fun hlt => H.norm_liftedActionCoeff_lt_one z hz Q hQ m ?_⟩
    have h0 : aeval F.y Q - aeval F.y (0 : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) ∈ I := by
      rw [map_zero, sub_zero]; exact (hQ.mem_iff_norm_lt_one H.hI).2 hlt
    have := H.linearSubstOfMatrix_coeff_sub_mem Q 0 h0 m
    simpa using this
  zero z := by simp [ActionLiftConditions.liftedActionCoeff]
  fin z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(linearSubstOfMatrix γ Q).natDegree, fun m hm => H.norm_liftedActionCoeff_lt_one z hz Q hQ m ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]; exact I.zero_mem
  add m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a + b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_add_le_one ha hb
    have hQab : IsCongrLiftModIdeal K' x I ((a + b : CC) : P) (aeval F.y (Qa + Qb)) := by
      push_cast; rw [map_add]; exact hQa.add H.hI hQb
    have h := ((H.isCongrLiftModIdeal_liftedActionCoeff _ hab _ hQab m).sub H.hI (H.isCongrLiftModIdeal_liftedActionCoeff a ha Qa hQa m)).sub H.hI (H.isCongrLiftModIdeal_liftedActionCoeff b hb Qb hQb m)
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  mul m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a * b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_mul_le_one ha hb
    have hQab : IsCongrLiftModIdeal K' x I ((a * b : CC) : P) (aeval F.y (Qa * Qb)) := by
      push_cast; rw [map_mul]; exact hQa.mul H.hI hQb
    have hs := IsCongrLiftModIdeal.sum H.hI (Finset.range (m + 1)) (w := fun i => (H.liftedActionCoeff i a : P) * H.liftedActionCoeff (m - i) b)
      (W := fun i => aeval F.y ((linearSubstOfMatrix γ Qa).coeff i) * aeval F.y ((linearSubstOfMatrix γ Qb).coeff (m - i)))
      fun i _ => (H.isCongrLiftModIdeal_liftedActionCoeff a ha Qa hQa i).mul H.hI (H.isCongrLiftModIdeal_liftedActionCoeff b hb Qb hQb (m - i))
    have h := (H.isCongrLiftModIdeal_liftedActionCoeff _ hab _ hQab m).sub H.hI hs
    rw [map_mul, Polynomial.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  iter l m a ha := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one a ha
    have h1 := H.isCongrLiftModIdeal_liftedActionCoeff a ha Q hQ m
    have h2 := H.isCongrLiftModIdeal_liftedActionCoeff _ h1.1 _ h1 l
    have h3 := (IsCongrLiftModIdeal.natCast H.hI ((l + m).choose l)).mul H.hI (H.isCongrLiftModIdeal_liftedActionCoeff a ha Q hQ (l + m))
    have h := h2.sub H.hI h3
    rw [linearSubstOfMatrix_coeff_comp_coeff H.one, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_natCast,
      ← Nat.choose_symm_add] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  base m z hm hz hz1 := by
    obtain ⟨c, hc⟩ := hbase z hz hz1
    have hc' : IsCongrLiftModIdeal K' x I z (aeval F.y (C c)) := by rwa [aeval_C, MvPolynomial.algebraMap_eq]
    refine H.norm_liftedActionCoeff_lt_one z hz1 _ hc' m ?_
    rw [linearSubstOfMatrix_C, Polynomial.coeff_C, if_neg hm.ne', map_zero]; exact I.zero_mem
  ne := by
    obtain ⟨n, a, hn, hnot⟩ := exists_aeval_linearSubstOfMatrix_X_coeff_notMem F γ H.one.1 H.ne1
    obtain ⟨z, hz⟩ := H.exists_isCongrLiftModIdeal_aeval (X a)
    have h := H.isCongrLiftModIdeal_liftedActionCoeff z hz.1 _ hz n
    refine ⟨n, z, hn, hz.1, le_antisymm h.1 (not_lt.1 fun hlt => hnot ((h.mem_iff_norm_lt_one H.hI).2 hlt))⟩
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
