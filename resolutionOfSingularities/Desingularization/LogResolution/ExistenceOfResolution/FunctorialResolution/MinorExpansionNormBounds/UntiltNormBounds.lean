import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.MinorExpansions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferCondition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.UntiltNormBounds
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_congr_span {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x * y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y := by
  obtain ⟨-, hmul, -, -, -, hle1, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [hmul]
  exact mul_le_of_le_one_left zero_le (hle1 x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {ι : Type*} (s : Finset ι) (f : ι → WittVector p O)
    (r : NNReal) (hf : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (f i) ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∑ i ∈ s, f i) ≤ r := by
  classical
  obtain ⟨-, -, hadd, -, hzero, -, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, (hzero 0).2 (zero_mem _)]
    exact zero_le
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hadd _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_neg {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [show -x = (-1) * x by ring, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_det_mul_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {c n : ℕ} (M : Matrix (Fin c) (Fin n) (WittVector p O))
    (Q : Matrix (Fin n) (Fin c) (WittVector p O)) (S : NNReal)
    (hM : ∀ s : Fin c → Fin n, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (M.submatrix id s).det ≤ S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (M * Q).det ≤ S := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_mul_eq_sum_submatrix]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le Vp hξ _ _ _ fun s _ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le Vp hξ _ _).trans (hM s)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.UntiltNormBounds
