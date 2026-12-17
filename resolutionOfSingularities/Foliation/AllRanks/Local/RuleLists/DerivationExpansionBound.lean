import Foliation.AllRanks.Local.RuleLists.ExpansionFormulaCoefficients
import Foliation.Curves.Local.Derivations.MonomialValuation
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.CodimOne.CurvesInputs.CurvesLemmasWhenSharpRingIsO
import Foliation.CodimOne.CurvesInputs.DerivationsOfLiftedField
namespace Foliation.AllRanks.Local.RuleLists end Foliation.AllRanks.Local.RuleLists

universe u

namespace Foliation.AllRanks.Local.RuleLists.ExpansionFormula

open Curves.LocalToGlobal Curves.Local.Derivations Curves.Local.BoundedCase CoordinateDerivation Foliation.Statement
open CodimOne.CurvesInputs
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.AllRanks.Local.RuleLists.remainderExponents_mem_divisibleValueGroup {C CT : ℝ} {Mv : Fin S.dim → ℝ} (hCG : C ∈ divisibleValueGroup S.residueField) (hCTG : CT ∈ divisibleValueGroup S.residueField)
    (hMvG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField) : ∀ Nr ∈ remainderExponents S C CT Mv, Nr ∈ divisibleValueGroup S.residueField := by
  rintro Nr (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, l, -, -, rfl⟩) | ⟨l, l', l'', -, -, -, rfl⟩)
  · exact sub_mem (sub_mem (hMvG j) hCG) hCTG
  · exact sub_mem (hMvG j) hCG
  · exact sub_mem (sub_mem (hMvG i) (hMvG l)) hCG
  · exact sub_mem (sub_mem (add_mem (hMvG l') (hMvG l'')) (hMvG l)) hCG

theorem _root_.Foliation.AllRanks.Local.RuleLists.memMonomialMulLogDerivations_sub_principalPart_of_mem_Osh (hS : S.IsStandardRings) (X : Derivation k E E) (hfp : ∀ p, derivCoordCoeff S X p ∈ S.strictHenselization)
    {fpc : S.CoordIndex → Fin S.dim → E} {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E}
    {elll : Fin S.dim → Fin S.dim → Fin S.dim → E} (hE : HasCoefficientExpansions S X fpc aij Bco eli elll)
    {C : ℝ} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {Mv : Fin S.dim → ℝ} {N : ℝ}
    (hc : c.IsTowerChart) (hCq : S.IsCentreBoundAdmissible Cq) (hReq : S.ChartMeetsDynamicRequirements Cq c) (hCG : C ∈ divisibleValueGroup S.residueField)
    (hEpCT : S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0)
    (hEpq : ∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0)
    (hMvL : ∀ i, Mv i ∈ c.lattice)
    (hlist : ∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, S.liftedMonomial C * h ∈ S.chartScaledHenselization c Mv)
    (hNG : N ∈ divisibleValueGroup S.residueField)
    (hrem : ∀ Nr ∈ remainderExponents S C (S.centreBound Cq c.dataPairs) Mv, S.frame.valuePow (Nr - N) ∈ c.stageRing 0) :
    MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial N) (X - principalPart S X Bco Mv) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hC1, -, -, -, -, -, -, h7S, -, -, -, -, -, h10, -⟩ :=
    allStatements_of_std S.residueField S.frame hS.frame_standard
  have hReg : RegularSystemOfParametersAlgebraicIndependent.{u} := regularSystemOfParametersAlgebraicIndependent
  have hL1 : CoefficientFieldLifts S := StrictHenselianSetting.coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS hReg (isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)
  have hL5 : Curves.LocalToGlobal.TowerDerivationsBoundedOnCharts S := towerDerivationsBoundedOnCharts_of_chartDerivationLatticeBasis S hS h10
  have hD5 : ChartScaledHenselizationIsRegular S := chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS hL1 hC1 h7S h10
  have hDer : DualDerivationsExist S := dualDerivationsExist_of_coefficientFieldLifts S hS hL1
  have hLatG : ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup S.residueField := by
    intro γ hγ
    have : c.lattice ≤ (divisibleValueGroup S.residueField).toAddSubgroup :=
      (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
    exact this hγ
  have hCTG : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  have hMvG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => hLatG _ (hMvL i)
  set CT := S.centreBound Cq c.dataPairs with hCTdef
  set R := S.chartScaledHenselization c Mv with hRdef
  have hnN : -N ∈ divisibleValueGroup S.residueField := neg_mem hNG

  have hXR0 : ∀ {N' : ℝ}, N' ∈ divisibleValueGroup S.residueField → S.frame.valuePow N' ∈ c.stageRing 0 → S.liftedMonomial N' ∈ R := fun _ h0 =>
    DerivationFormula.chartRing_subset_R c Mv (lift_mem_chartRing hS hL1 h7S hc (TowerChart.R_monotone c (Nat.zero_le _) h0))
  have hRemG := remainderExponents_mem_divisibleValueGroup hCG hCTG hMvG
  have hRem : ∀ Nr ∈ remainderExponents S C CT Mv, S.liftedMonomial (Nr - N) ∈ R := fun Nr h =>
    hXR0 (sub_mem (hRemG Nr h) hNG) (hrem Nr h)
  have hRemG' : ∀ Nr ∈ remainderExponents S C CT Mv, Nr - N ∈ divisibleValueGroup S.residueField := fun Nr h => sub_mem (hRemG Nr h) hNG

  have hfpc : ∀ p j, S.liftedMonomial C * fpc p j ∈ R := fun p j => hlist _ (Or.inr (Or.inl ⟨p, j, rfl⟩))
  have haij : ∀ i j, S.liftedMonomial C * aij i j ∈ R := fun i j =>
    hlist _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩))))
  have heli : ∀ l i, S.liftedMonomial C * eli l i ∈ R := fun l i =>
    hlist _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, i, rfl⟩)))))))
  have helll : ∀ l l' l'', S.liftedMonomial C * elll l l' l'' ∈ R := fun l l' l'' =>
    hlist _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, l', l'', rfl⟩)))))))
  have hXX : ∀ {a b d f : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → d ∈ divisibleValueGroup S.residueField → f ∈ divisibleValueGroup S.residueField →
      a + b = d + f → S.liftedMonomial a * S.liftedMonomial b = S.liftedMonomial d * S.liftedMonomial f := by
    intro a b d f ha hb hd hf h
    rw [← xpow_add hS hL1 ha hb, h, xpow_add hS hL1 hd hf]
  have hX3 : ∀ {a b c' d f : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → c' ∈ divisibleValueGroup S.residueField → d ∈ divisibleValueGroup S.residueField →
      f ∈ divisibleValueGroup S.residueField → a + b + c' = d + f → S.liftedMonomial a * S.liftedMonomial b * S.liftedMonomial c' = S.liftedMonomial d * S.liftedMonomial f := by
    intro a b c' d f ha hb hc' hd hf h
    rw [← xpow_add hS hL1 ha hb, ← xpow_add hS hL1 (add_mem ha hb) hc', h, xpow_add hS hL1 hd hf]
  have hωR : ∀ j, S.scaledParam Mv j ∈ R := fun j => DerivationFormula.omega_mem_R c Mv j
  have hratR : ∀ q : ℚ, (q : E) ∈ R := fun q => by
    rw [← map_ratCast (algebraMap k E) q]; exact R.algebraMap_mem _

  have T1 : ∀ (j : Fin S.dim) (s : E), S.liftedMonomial C * s ∈ R → S.liftedMonomial (-N) * (S.regularParams j * s) ∈ R := by
    intro j s hs
    have hmem : Mv j - C ∈ remainderExponents S C CT Mv := Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    have hx := hRem _ hmem
    have hEq : S.liftedMonomial (-N) * S.liftedMonomial (Mv j) = S.liftedMonomial (Mv j - C - N) * S.liftedMonomial C :=
      hXX hnN (hMvG j) (hRemG' _ hmem) hCG (by ring)
    rw [n_eq_xpow_mul_omega hS hL1 hDer hMvG j]
    have : S.liftedMonomial (-N) * (S.liftedMonomial (Mv j) * S.scaledParam Mv j * s) = S.liftedMonomial (Mv j - C - N) * S.scaledParam Mv j * (S.liftedMonomial C * s) := by
      linear_combination (S.scaledParam Mv j * s) * hEq
    rw [this]
    exact R.mul_mem (R.mul_mem hx (hωR j)) hs

  have T0 : ∀ (j : Fin S.dim) (s : E), S.liftedMonomial C * s ∈ R → S.liftedMonomial (-N) * (S.regularParams j * s) * S.liftedMonomial (-CT) ∈ R := by
    intro j s hs
    have hmem : Mv j - C - CT ∈ remainderExponents S C CT Mv := Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
    have hx := hRem _ hmem
    have hEq : S.liftedMonomial (-N) * S.liftedMonomial (Mv j) * S.liftedMonomial (-CT) = S.liftedMonomial (Mv j - C - CT - N) * S.liftedMonomial C :=
      hX3 hnN (hMvG j) (neg_mem hCTG) (hRemG' _ hmem) hCG (by ring)
    rw [n_eq_xpow_mul_omega hS hL1 hDer hMvG j]
    have : S.liftedMonomial (-N) * (S.liftedMonomial (Mv j) * S.scaledParam Mv j * s) * S.liftedMonomial (-CT) =
        S.liftedMonomial (Mv j - C - CT - N) * S.scaledParam Mv j * (S.liftedMonomial C * s) := by
      linear_combination (S.scaledParam Mv j * s) * hEq
    rw [this]
    exact R.mul_mem (R.mul_mem hx (hωR j)) hs

  have hGp : ∀ p, tauCoeffRemainder S X p = ∑ j, S.regularParams j * fpc p j := fun p => by
    unfold tauCoeffRemainder; linear_combination hE.1 p
  have hSig : ∀ i, S.liftedMonomial (-N) * tauCoeffRemainderWeighted S X Mv i ∈ R := by
    intro i
    unfold tauCoeffRemainderWeighted
    rw [Finset.mul_sum]
    refine sum_mem fun p _ => ?_
    rw [← mul_assoc, hGp, Finset.mul_sum]
    exact R.mul_mem (sum_mem fun j _ => T1 j _ (hfpc p j)) (hratR _)

  set A : S.CoordIndex → E := fun p => S.liftedMonomial (-N) * tauCoeffRemainder S X p * S.liftedMonomial (-CT) with hAdef
  have hAR : ∀ p, A p ∈ R := by
    intro p
    simp only [hAdef]
    rw [hGp, Finset.mul_sum, Finset.sum_mul]
    exact sum_mem fun j _ => T0 j _ (hfpc p j)
  set B : Fin S.dim → E := fun i => S.liftedMonomial (-N) * ((∑ j, S.regularParams j * aij i j) - tauCoeffRemainderWeighted S X Mv i) with hBdef
  have hBR : ∀ i, B i ∈ R := by
    intro i
    simp only [hBdef]
    rw [mul_sub, Finset.mul_sum]
    exact R.sub_mem (sum_mem fun j _ => T1 j _ (haij i j)) (hSig i)
  have hClR : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-N) * omegaRemainderCoeff S X Bco Mv l ∈ R := by
    intro l hl
    rw [omegaRemainderCoeff_of_ge hS hL1 hDer hMvG X hfp hE l hl, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine R.sub_mem (R.add_mem (sum_mem fun i _ => ?_) (sum_mem fun l' _ => ?_)) ?_
    · split_ifs with hi
      · have hmem : Mv i - Mv l - C ∈ remainderExponents S C CT Mv := Or.inl (Or.inr ⟨i, l, hi, hl, rfl⟩)
        have hx := hRem _ hmem
        have hEq : S.liftedMonomial (-N) * S.liftedMonomial (Mv i - Mv l) = S.liftedMonomial (Mv i - Mv l - C - N) * S.liftedMonomial C :=
          hXX hnN (sub_mem (hMvG i) (hMvG l)) (hRemG' _ hmem) hCG (by ring)
        have : S.liftedMonomial (-N) * (S.liftedMonomial (Mv i - Mv l) * S.scaledParam Mv i * eli l i) =
            S.liftedMonomial (Mv i - Mv l - C - N) * S.scaledParam Mv i * (S.liftedMonomial C * eli l i) := by
          linear_combination (S.scaledParam Mv i * eli l i) * hEq
        rw [this]
        exact R.mul_mem (R.mul_mem hx (hωR i)) (heli l i)
      · rw [mul_zero]; exact R.zero_mem
    · rw [Finset.mul_sum]
      refine sum_mem fun l'' _ => ?_
      split_ifs with h2
      · have hmem : Mv l' + Mv l'' - Mv l - C ∈ remainderExponents S C CT Mv :=
          Or.inr ⟨l, l', l'', hl, h2.1, h2.2, rfl⟩
        have hx := hRem _ hmem
        have hEq : S.liftedMonomial (-N) * S.liftedMonomial (Mv l' + Mv l'' - Mv l) = S.liftedMonomial (Mv l' + Mv l'' - Mv l - C - N) * S.liftedMonomial C :=
          hXX hnN (sub_mem (add_mem (hMvG l') (hMvG l'')) (hMvG l)) (hRemG' _ hmem) hCG (by ring)
        have : S.liftedMonomial (-N) * (S.liftedMonomial (Mv l' + Mv l'' - Mv l) * (S.scaledParam Mv l' * S.scaledParam Mv l'') *
            elll l l' l'') =
            S.liftedMonomial (Mv l' + Mv l'' - Mv l - C - N) * (S.scaledParam Mv l' * S.scaledParam Mv l'') * (S.liftedMonomial C * elll l l' l'') := by
          linear_combination (S.scaledParam Mv l' * S.scaledParam Mv l'' * elll l l' l'') * hEq
        rw [this]
        exact R.mul_mem (R.mul_mem hx (R.mul_mem (hωR l') (hωR l''))) (helll l l' l'')
      · rw [mul_zero]; exact R.zero_mem
    · rw [mul_left_comm]; exact R.mul_mem (hωR l) (hSig l)

  obtain ⟨-, -, hL5c⟩ := (hL5 Cq hCq).2 c hc
  have hθ := hL5c hReq hEpCT (fun p => hEpq p)
  choose θ hθL hθv using hθ
  set V : Derivation k E E := (∑ p, A p • (S.liftedMonomial CT • S.coordDerivationScaled Mv p)) +
    ∑ i : Fin S.dim, (if (i : ℕ) < S.numRoots then B i • (S.scaledParam Mv i • S.scaledParamDerivation Mv i)
      else (S.liftedMonomial (-N) * omegaRemainderCoeff S X Bco Mv i) • S.scaledParamDerivation Mv i) with hVdef
  refine ⟨V, ?_, ?_⟩
  · refine DerivationFormula.add_mem_logDerivations (DerivationFormula.sum_mem_logDerivations _ _ fun p _ => DerivationFormula.smul_mem_logDerivations (hAR p)
      (xpow_smul_coordDerivationScaled_mem_chartLogDerivations hS hL1 hDer h7S hD5 hc hMvG hMvL hCTG p (θ p) (hθL p) (hθv p))) (DerivationFormula.sum_mem_logDerivations _ _ fun i _ => ?_)
    split_ifs with hi
    · exact DerivationFormula.smul_mem_logDerivations (hBR i) (omega_smul_scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7S hD5 hc hMvG hMvL i hi)
    · exact DerivationFormula.smul_mem_logDerivations (hClR i (not_lt.1 hi)) (scaledParamDerivation_mem_chartLogDerivations_of_le hS hL1 hDer h7S hD5 hc hMvG hMvL i (not_lt.1 hi))
  · have hX1 : S.liftedMonomial N * S.liftedMonomial (-N) = 1 := by
      rw [xpow_neg hS hL1 hNG]; exact mul_inv_cancel₀ (xpow_ne_zero hS hL1 hNG)
    have hX2 : S.liftedMonomial (-CT) * S.liftedMonomial CT = 1 := by
      rw [xpow_neg hS hL1 hCTG]; exact inv_mul_cancel₀ (xpow_ne_zero hS hL1 hCTG)
    rw [sub_principalPart_eq_sum hS hL1 hDer X Bco Mv hMvG, hVdef, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      simp only [hAdef]
      linear_combination (-(tauCoeffRemainder S X p)) * (S.liftedMonomial (-CT) * S.liftedMonomial CT) * hX1 - tauCoeffRemainder S X p * hX2
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [smul_smul, smul_smul]
        congr 1
        simp only [hBdef]
        rw [omegaRemainderCoeff_of_lt hS hL1 hDer hMvG X hfp hE i hi]
        linear_combination (-(S.scaledParam Mv i * ((∑ j, S.regularParams j * aij i j) - tauCoeffRemainderWeighted S X Mv i))) * hX1
      · rw [smul_smul]
        congr 1
        linear_combination (-(omegaRemainderCoeff S X Bco Mv i)) * hX1

end Foliation.AllRanks.Local.RuleLists.ExpansionFormula

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem memMonomialMulLogDerivations_sub_principalPart_of_chartAdaptedToDerivation : DerivationExpansionFormula (k := k) (Ω := Ω) (E := E) := by
  intro S hS X hX fpc aij Bco eli elll hE C M0 Cq c Mv N hCh hNG hrem
  obtain ⟨hc, hCq, hReq, hCG, -, -, -, -, -, -, hEpCT, hEpq, hMv, hlist⟩ := hCh
  exact memMonomialMulLogDerivations_sub_principalPart_of_mem_Osh hS.toIsStandardRings X (fun p => hS.toIsStandardRings.kummerNormalization_le (ExpansionFormula.derivCoordCoeff_mem_Osharp hS.toIsStandardRings hX p)) hE hc hCq hReq
    hCG hEpCT hEpq (fun i => (hMv i).2.2.1) hlist hNG (fun Nr h => (hrem Nr h).2)

end Foliation.AllRanks.Local.RuleLists
