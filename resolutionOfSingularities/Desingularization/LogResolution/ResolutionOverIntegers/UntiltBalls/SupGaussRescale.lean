import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Mathlib.RingTheory.MvPowerSeries.Trunc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def totalDegree {n : ℕ} (I : Fin n →₀ ℕ) : ℕ := I.sum fun _ k => k

noncomputable def boxIndex (n D : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => D)

theorem le_boxIndex_iff {n D : ℕ} (I : Fin n →₀ ℕ) : I ≤ boxIndex n D ↔ ∀ i, I i ≤ D := by
  rw [Finsupp.le_def]; simp [boxIndex]

theorem le_totalDegree {n : ℕ} (I : Fin n →₀ ℕ) (i : Fin n) : I i ≤ totalDegree I := by
  by_cases hi : I i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)

theorem succ_le_totalDegree_of_not_le_boxIndex {n D : ℕ} (I : Fin n →₀ ℕ) (h : ¬ I ≤ boxIndex n D) : D + 1 ≤ totalDegree I := by
  rw [le_boxIndex_iff] at h; push Not at h
  obtain ⟨i, hi⟩ := h
  exact hi.trans_le (le_totalDegree I i)

theorem finite_setOf_totalDegree_lt (n N : ℕ) : {I : Fin n →₀ ℕ | totalDegree I < N}.Finite :=
  (Set.finite_Iic (boxIndex n N)).subset fun I hI => by
    simp only [Set.mem_setOf_eq] at hI
    rw [Set.mem_Iic, le_boxIndex_iff]
    exact fun i => (le_totalDegree I i).trans hI.le

theorem coeff_rescaleByTeichmuller {n : ℕ} (σ : O) (G : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I (rescaleByTeichmuller σ G)
      = WittVector.teichmuller p σ ^ totalDegree I * MvPowerSeries.coeff I G := by
  rw [rescaleByTeichmuller, MvPowerSeries.coeff_rescale]
  congr 1
  unfold Finsupp.prod totalDegree Finsupp.sum
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem apply_coe_eq_eval_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) (P : MvPolynomial (Fin n) (WittVector p O)) :
    ψ (P : MvPowerSeries (Fin n) (WittVector p O))
      = MvPolynomial.eval (fun i => WittVector.teichmuller p (ε i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C, SchwarzLemma.apply_C, MvPolynomial.eval_C]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, hP, hQ, map_add]
  | mul_X P i hP => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hP, hψ.2 i, map_mul,
      MvPolynomial.eval_X]

noncomputable def divTeichmullerPow {n : ℕ} (σ : O) (D : ℕ) (G : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  fun I => WittVector.teichmuller p σ ^ (totalDegree I - (D + 1)) * MvPowerSeries.coeff I G

theorem rescaleByTeichmuller_eq_C_mul_divTeichmullerPow {n : ℕ} (σ : O) (D : ℕ) (G : MvPowerSeries (Fin n) (WittVector p O))
    (hG : ∀ I, I ≤ boxIndex n D → MvPowerSeries.coeff I G = 0) :
    rescaleByTeichmuller σ G = MvPowerSeries.C (WittVector.teichmuller p σ ^ (D + 1)) * divTeichmullerPow σ D G := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_rescaleByTeichmuller, MvPowerSeries.coeff_C_mul]
  show _ = WittVector.teichmuller p σ ^ (D + 1) *
    (WittVector.teichmuller p σ ^ (totalDegree I - (D + 1)) * MvPowerSeries.coeff I G)
  by_cases hI : I ≤ boxIndex n D
  · rw [hG I hI]; simp
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (succ_le_totalDegree_of_not_le_boxIndex I hI)]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison
