import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventuallyStableToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.DominantCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
namespace ProductChartOfGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem valuation_evalAt_le_of_coeff_le {m : ℕ} {b : Fin m → Ω} (hb : ∀ i, w (b i) = 1) (p : MvPolynomial (Fin m) K) (M : ℝ≥0)
    (h : ∀ d, w ((p.coeff d : K) : Ω) ≤ M) : w (evalAt K b p) ≤ M := by
  rw [evalAt, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, hb, one_pow, Finset.prod_const_one, mul_one]
  exact h d

theorem finSuccEquiv_rename_succ {R : Type u} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} (hG : IsGaussTuple w K.val a 1) :
    IsGaussTuple w K.val (Fin.tail a) 1 := by
  refine ⟨fun i => hG.1 i.succ, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ p) (d.mapDomain Fin.succ)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective _), MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussVariable_head {N : ℕ} {a : Fin (N + 1) → Ω} (hG : IsGaussTuple w K.val a 1) :
    IsGaussVariable w (K ⊔ adjoin k (Set.range (Fin.tail a))) (a 0) := by
  classical
  have ha0 : w (a 0) = 1 := hG.1 0
  have hta : ∀ i, w (Fin.tail a i) = 1 := fun i => hG.1 i.succ
  refine ⟨fun h => by rw [h, map_zero] at ha0; exact zero_ne_one ha0, fun G hGK i => ?_⟩
  rw [ha0, one_pow, mul_one]
  have key : ∀ j, ∃ P Q : MvPolynomial (Fin N) K, evalAt K (Fin.tail a) Q ≠ 0 ∧
      G.coeff j = evalAt K (Fin.tail a) P / evalAt K (Fin.tail a) Q := by
    intro j
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalAt_div_evalAt_of_mem_supAdjoinRange (hGK j)
    by_cases hQ : evalAt K (Fin.tail a) Q = 0
    · refine ⟨0, 1, by simp [evalAt], ?_⟩
      rw [hPQ, hQ, div_zero]; simp [evalAt]
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using key
  set d := G.natDegree
  by_cases hid : d < i
  · rw [G.coeff_eq_zero_of_natDegree_lt hid, map_zero]; exact bot_le
  push Not at hid
  set T := Finset.range (d + 1) with hT
  have hiT : i ∈ T := Finset.mem_range.2 (Nat.lt_succ_of_le hid)
  set evt := evalAt K (Fin.tail a) with hevt
  have evt_mul : ∀ p q, evt (p * q) = evt p * evt q := fun p q => by simp [evt, evalAt]
  have evt_prod : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin N) K), evt (∏ j ∈ s, f j) = ∏ j ∈ s, evt (f j) :=
    fun s f => by simp [evt, evalAt, MvPolynomial.eval₂_prod]
  let Qt := ∏ j ∈ T, Q j
  let Pt : ℕ → MvPolynomial (Fin N) K := fun j => P j * ∏ l ∈ T.erase j, Q l
  have hQt : evt Qt ≠ 0 := by rw [evt_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  have hcoef : ∀ j ∈ T, G.coeff j * evt Qt = evt (Pt j) := by
    intro j hj
    have hQj := hQ j
    show G.coeff j * evt (∏ l ∈ T, Q l) = evt (P j * ∏ l ∈ T.erase j, Q l)
    rw [evt_mul, evt_prod, evt_prod, ← Finset.mul_prod_erase T (fun l => evt (Q l)) hj, hPQ j]
    field_simp
  let F : MvPolynomial (Fin (N + 1)) K := ∑ j ∈ T, MvPolynomial.rename Fin.succ (Pt j) * MvPolynomial.X 0 ^ j
  have hFev : evalAt K a F = evt Qt * G.eval (a 0) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    simp only [F, evalAt, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    change evt (Pt j) * a 0 ^ j = evt Qt * (G.coeff j * a 0 ^ j)
    rw [← hcoef j hj]; ring
  have hFc : ∀ m : Fin N →₀ ℕ, F.coeff (m.cons i) = (Pt i).coeff m := by
    intro m
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [F, map_sum, map_mul, map_pow, finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd hiT h), if_pos rfl]
  have hP : w (evt (Pt i)) ≤ w (evalAt K a F) := by
    refine valuation_evalAt_le_of_coeff_le hta _ _ fun m => ?_
    have := hG.2 F (m.cons i)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    rw [← hFc]; exact this
  have hw0 : w (evt Qt) ≠ 0 := (map_ne_zero w).2 hQt
  have h1 : w (G.coeff i) * w (evt Qt) ≤ w (G.eval (a 0)) * w (evt Qt) := by
    rw [← map_mul, hcoef i hiT, ← map_mul, mul_comm, ← hFev]; exact hP
  exact le_of_mul_le_mul_right h1 (pos_iff_ne_zero.2 hw0)

end ProductChartOfGaussTuple
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
