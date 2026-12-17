import Foliation.AllRanks.Local.DenseDecomposition.NormalMatrixApproximationStatement
import Foliation.Curves.Local.NormalModule.ZetaDerivativeLinearization
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def denseEvalConnectionEntry (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (Cev : ℝ) (i q : Fin S.trdeg) : Ω :=
  F.valuePow (zd.radius q - zd.radius i) * S.denseEval zd Cev (S.approxConnectionEntry zd i q)

def DenseCoordinateDerivativeExpansion (S : DenseBlockData F) (C N : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  S.IsCoeffBound C → ∀ Ca : ℝ, (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
  N ∈ c.lattice →
  (∀ i q : Fin S.trdeg, F.valuePow (zd.radius q - zd.radius i + S.minDenseExponent zd - 2 * C - S.thickExponentDefect c - N) ∈ c.stageRing 0) →
  (∀ i, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.derivationOfDenseDifference zd i)) ∧
  (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
  ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i, F.valuePow Cev * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks) →
    (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
    (∀ i, S.normalizedEvalDerivative zd Cev i ∈ S.towerTopField ∧ ∀ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q ∈ S.towerTopField) ∧
    ∀ i, S.InXPowMulChart c N (S.derivationFn (S.denseCoordinate zd i) -
      (S.normalizedEvalDerivative zd Cev i + ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q - S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i))

def DenseCoordinateDerivativeExpansionForAllData (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock →
    ∀ (C N : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense), Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansion S C N zd c

theorem zetaDerivativeLinearForm_of_denseCoordinateDerivativeExpansion (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C M s0 : ℝ) (zd : BlockData Ω S.trdeg)
    (c : TowerChart F S.towerSnocDense) (hgen : Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansion S C (S.thresholdExponent M s0 C (S.thickExponentDefect c)) zd c)
    (hL3 : ∀ Ca, S.AdmissibleChartFrames C Ca zd c) : S.ZetaDerivativeLinearForm C M s0 zd c := by
  intro hCB hM hs0 hrho Ca hCa hadm hxs0 hN
  have hF : F.IsMonomialFrame := hS.standard.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  have hc2 : 0 < S.trdeg := hL1.1.1
  have L3 := hL3 Ca hCB hCa hadm
  have hρmin := DenseBlockData.rhoMin_eq_of_arithProgression S zd M s0 hrho hc2
  have hexp : ∀ i q : Fin S.trdeg, F.valuePow (zd.radius q - zd.radius i + S.minDenseExponent zd - 2 * C - S.thickExponentDefect c -
      S.thresholdExponent M s0 C (S.thickExponentDefect c)) ∈ c.stageRing 0 := by
    intro i q
    obtain ⟨kk, -, hk⟩ := exists_nat_mul_abs_eq_expanded S.trdeg M s0 C (S.thickExponentDefect c) i q i.isLt q.isLt
    have e : zd.radius q - zd.radius i + S.minDenseExponent zd - 2 * C - S.thickExponentDefect c - S.thresholdExponent M s0 C (S.thickExponentDefect c) =
        (kk : ℝ) * |s0| := by
      rw [hρmin, hrho, hrho]
      unfold DenseBlockData.thresholdExponent denseExponentSeqMin
      linarith
    rw [e, xpow_natCast_mul hF (abs_mem_divisibleValueGroup hs0)]
    exact pow_mem hxs0 kk
  obtain ⟨hg, hBa, hmain⟩ := hgen hCB Ca hCa hadm hN hexp
  refine ⟨?_, hg, hBa, ?_⟩
  · calc ((M - 3 * C - 2 * S.trdeg * |s0| : ℝ) : EReal) - S.flatChart.totalGap
        ≤ ((M - 3 * C - 2 * S.trdeg * |s0| : ℝ) : EReal) - ((S.thickExponentDefect c : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl L3.1.2.1
      _ = ((M - 3 * C - 2 * S.trdeg * |s0| - S.thickExponentDefect c : ℝ) : EReal) := (EReal.coe_sub _ _).symm
      _ ≤ _ := by
          unfold DenseBlockData.thresholdExponent
          exact_mod_cast (by linarith [hCB.2.1])
  · intro Cev hCev hCev0 hg' hB'
    obtain ⟨hmem, hD⟩ := hmain Cev hCev hCev0 hg' hB'
    have hq' : ∀ i q : Fin S.trdeg, (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 ∈ divisibleValueGroup K := by
      intro i q
      have : (((q : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) * s0 =
          (((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) - 1 : ℤ) * s0 := by push_cast; ring
      rw [this]; exact Foliation.Curves.Local.NormalModule.intCast_mul_mem_divisibleValueGroup hs0 _
    have hHv : ∀ i q, F.valuePow s0 * S.normalizedEvalConnection zd Cev s0 i q = Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q := by
      intro i q
      unfold DenseBlockData.normalizedEvalConnection Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry
      rw [← mul_assoc, ← xpow_add_of_mem_divisibleValueGroup hF hs0 (hq' i q), hrho, hrho]
      congr 2; ring
    have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hS.tower_maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
    refine ⟨fun i => ⟨(hmem i).1, fun q => ?_⟩, fun i => ?_⟩
    · have hx : F.valuePow (-s0) ∈ S.towerTopField := hL0 (hB.1 _ (neg_mem hs0))
      have e : S.normalizedEvalConnection zd Cev s0 i q = F.valuePow (-s0) * Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q := by
        rw [← hHv, ← mul_assoc, xpow_neg_mul_xpow hF hs0, one_mul]
      rw [e]; exact S.towerTopField.mul_mem hx ((hmem i).2 q)
    · have e : F.valuePow s0 * ∑ q, S.normalizedEvalConnection zd Cev s0 i q * S.denseCoordinate zd q =
          ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, hHv]
      rw [e]; exact hD i

theorem minDenseExponent_eq_and_denseCoordinateDerivativeExpansion_of_radius_eq_sub (S : DenseBlockData F) (hc2 : 0 < S.trdeg) (C M lamx Lal : ℝ) (lam : Fin S.trdeg → ℝ)
    (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) (hrho : ∀ i, zd.radius i = M - lam i)
    (hmax : ∀ i, lam i ≤ lamx) (hatt : ∃ i, lam i = lamx)
    (hgen : Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansion S C (M - lamx - Lal - 2 * C - S.thickExponentDefect c) zd c) :
    S.IsCoeffBound C → ∀ Ca : ℝ, (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
    M - lamx - Lal - 2 * C - S.thickExponentDefect c ∈ c.lattice →
    (∀ i q : Fin S.trdeg, F.valuePow (lam i - lam q + Lal) ∈ c.stageRing 0) →
    S.minDenseExponent zd = M - lamx ∧
    (∀ i, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.derivationOfDenseDifference zd i)) ∧
    (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
    ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i, F.valuePow Cev * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks) →
      (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
      (∀ i, S.normalizedEvalDerivative zd Cev i ∈ S.towerTopField ∧ ∀ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q ∈ S.towerTopField) ∧
      ∀ i, S.InXPowMulChart c (M - lamx - Lal - 2 * C - S.thickExponentDefect c) (S.derivationFn (S.denseCoordinate zd i) -
        (S.normalizedEvalDerivative zd Cev i + ∑ q, Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry S zd Cev i q * S.denseCoordinate zd q - S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i)) := by
  intro hCB Ca hCa hadm hN hreq
  have hmin : S.minDenseExponent zd = M - lamx := by
    unfold DenseBlockData.minDenseExponent
    rw [dif_pos hc2]
    obtain ⟨i0, hi0⟩ := hatt
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ i0)).trans (by rw [hrho, hi0])
    · exact Finset.le_inf' _ _ fun l _ => by rw [hrho]; linarith [hmax l]
  refine ⟨hmin, hgen hCB Ca hCa hadm hN fun i q => ?_⟩
  have e : zd.radius q - zd.radius i + S.minDenseExponent zd - 2 * C - S.thickExponentDefect c - (M - lamx - Lal - 2 * C - S.thickExponentDefect c) =
      lam i - lam q + Lal := by
    rw [hmin, hrho, hrho]; ring
  rw [e]; exact hreq i q

end Foliation.AllRanks.Local.DenseDecomposition
