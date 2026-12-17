import Foliation.Curves.LocalToGlobal.DerivationFormulaCoefficients
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal
namespace Foliation.Curves.LocalToGlobal.StrictHenselianSetting end Foliation.Curves.LocalToGlobal.StrictHenselianSetting

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting HenselisationDerivation DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.StrictHenselianSetting.blockLength_le (l : Fin S.dim) : S.blockLength l ≤ S.dim := by
  unfold blockLength
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem _root_.Foliation.Curves.LocalToGlobal.StrictHenselianSetting.blockPosition_le (hS : S.IsStandard) (i : Fin S.dim) : S.blockPosition i ≤ S.dim := by
  by_cases hi : (i : ℕ) < S.numRoots
  · rw [hS.blockPosition_eq_zero i hi]; exact Nat.zero_le _
  · by_cases hA : S.ExistsNonzeroParamResidue
    · rw [hS.blockPosition_eq_zero_of_existsNonzeroParamResidue hA i]; exact Nat.zero_le _
    · exact ((hS.blockPosition_lt_and_injective_in_block hA i (not_lt.1 hi)).1.trans_le (blockLength_le i)).le

theorem _root_.Foliation.Curves.LocalToGlobal.StrictHenselianSetting.scaleExponent_eq (hS : S.IsStandard) (s0 M : ℝ) (i : Fin S.dim) :
    S.scaleExponent s0 M i = M + (if (i : ℕ) < S.numRoots then 1 else 0) * M + S.blockPosition i * s0 := by
  unfold scaleExponent
  split_ifs with hi
  · rw [hS.blockPosition_eq_zero i hi]; push_cast; ring
  · ring

theorem _root_.Foliation.Curves.LocalToGlobal.exists_nat_two_mul_abs_add_eq (e : ℕ) (s0 : ℝ) (m : ℤ) (hm : |m| ≤ 2 * e) :
    ∃ d : ℕ, 2 * e * |s0| + m * s0 = d * |s0| := by
  rcases le_total 0 s0 with h | h
  · refine ⟨(2 * e + m).toNat, ?_⟩
    have h1 : (0 : ℤ) ≤ 2 * e + m := by have := neg_abs_le m; omega
    have h2 : (((2 * e + m).toNat : ℕ) : ℝ) = ((2 * e + m : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    rw [abs_of_nonneg h, h2]; push_cast; ring
  · refine ⟨(2 * e - m).toNat, ?_⟩
    have h1 : (0 : ℤ) ≤ 2 * e - m := by have := le_abs_self m; omega
    have h2 : (((2 * e - m).toNat : ℕ) : ℝ) = ((2 * e - m : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    rw [abs_of_nonpos h, h2]; push_cast; ring

theorem _root_.Foliation.Curves.LocalToGlobal.abs_mem_divisibleValueGroup' {K : IntermediateField k Ω} {s : ℝ} (hs : s ∈ divisibleValueGroup K) : |s| ∈ divisibleValueGroup K := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]; exact hs
  · rw [abs_of_nonpos h]; exact neg_mem hs

theorem _root_.Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedMonomial_mul_mul_eq (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) {a b c d f : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField)
    (hc : c ∈ divisibleValueGroup S.residueField) (hd : d ∈ divisibleValueGroup S.residueField) (hf : f ∈ divisibleValueGroup S.residueField) (h : a + b + c = d + f) :
    S.liftedMonomial a * S.liftedMonomial b * S.liftedMonomial c = S.liftedMonomial d * S.liftedMonomial f := by
  rw [← DerivationFormula.X_add hS hL1 ha hb, ← DerivationFormula.X_add hS hL1 (add_mem ha hb) hc, h, DerivationFormula.X_add hS hL1 hd hf]

end DerivationFormula

theorem principalPartApproximation_of_dualDerivationsExist (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) (hL1 : CoefficientFieldLifts S)
    (hL4 : ScaledHenselizationPassesDown S) (hL5 : TowerDerivationsBoundedOnCharts S) (hD5 : ChartScaledHenselizationIsRegular S) (hDer : DualDerivationsExist S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) : PrincipalPartApproximation S Ch := by
  intro Cq hCq c s0 M hs0 hM hA hM0 hc hS0 hReq hLat hEp
  have hF := ChartDerivationExponent.isMonomialFrame_Fr hS
  have hT := ChartDerivationExponent.isTower_T' hS

  have hCTG : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := CT_mem_divisibleValueGroup hCq hc
  have hCG : Ch.scaleConstant ∈ divisibleValueGroup S.residueField := hCh.scaleConstant_spec.1
  have habsG : |s0| ∈ divisibleValueGroup S.residueField := abs_mem_divisibleValueGroup' hs0
  have hMvG : ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := by
    intro i; unfold scaleExponent; split_ifs
    · rw [two_mul]; exact add_mem hM hM
    · rw [← nsmul_eq_mul]; exact add_mem hM (nsmul_mem hs0 _)
  have hMvL : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := by
    intro i; unfold scaleExponent; split_ifs
    · rw [two_mul]; exact add_mem hLat.2.2.2.1 hLat.2.2.2.1
    · rw [← nsmul_eq_mul]; exact add_mem hLat.2.2.2.1 (nsmul_mem hLat.2.2.2.2 _)
  set Mv := S.scaleExponent s0 M with hMv
  set CT := S.centreBound Cq c.dataPairs with hCTdef
  set C2 := S.errorExponent Ch.scaleConstant CT s0 with hC2def
  set R := S.chartScaledHenselization c Mv with hRdef
  have hC2G : C2 ∈ divisibleValueGroup S.residueField := by
    rw [hC2def]; unfold errorExponent
    refine add_mem (add_mem hCG hCTG) ?_
    rw [show (2 : ℝ) * S.dim * |s0| = (2 * S.dim : ℕ) • |s0| by rw [nsmul_eq_mul]; push_cast; ring]
    exact nsmul_mem habsG _
  have hMC2 : M - C2 ∈ divisibleValueGroup S.residueField := sub_mem hM hC2G

  have hEpCT : S.frame.valuePow CT ∈ c.stageRing 0 := hEp _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hEpabs : S.frame.valuePow |s0| ∈ c.stageRing 0 := hEp _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hEpM : S.frame.valuePow M ∈ c.stageRing 0 := hEp _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have hEpq : ∀ p : S.extendedTower.Index, S.frame.valuePow (CT - c.radius p - Cq (c.center p)) ∈ c.stageRing 0 := fun p =>
    hEp _ (Or.inl (Or.inr ⟨p, Or.inr rfl⟩))
  have hEpMi : ∀ i, S.frame.valuePow (Mv i - Ch.minScale) ∈ c.stageRing 0 := fun i => hEp _ (Or.inr ⟨i, rfl⟩)
  have hRJ0 : ∀ {v : Ω}, v ∈ c.stageRing 0 → v ∈ c.stageRing S.extendedTower.numBlocks := fun hv => TowerChart.R_monotone c (Nat.zero_le _) hv

  have hXR0 : ∀ {N : ℝ}, N ∈ divisibleValueGroup S.residueField → S.frame.valuePow N ∈ c.stageRing 0 → S.liftedMonomial N ∈ R := fun _ h0 =>
    DerivationFormula.chartRing_subset_R c Mv (DerivationFormula.up_mem_chartRing hS hL1 h7 hc (hRJ0 h0))
  have hXR : ∀ (a b : ℕ) (m : ℤ), |m| ≤ 2 * S.dim →
      S.liftedMonomial (a * M + b * CT + (2 * S.dim * |s0| + m * s0)) ∈ R := by
    intro a b m hm
    obtain ⟨d, hd⟩ := exists_nat_two_mul_abs_add_eq S.dim s0 m hm
    rw [hd]
    have hN : (a : ℝ) * M + b * CT + d * |s0| = a • M + b • CT + d • |s0| := by
      simp only [nsmul_eq_mul]
    have hG : (a : ℝ) * M + b * CT + d * |s0| ∈ divisibleValueGroup S.residueField := by
      rw [hN]; exact add_mem (add_mem (nsmul_mem hM _) (nsmul_mem hCTG _)) (nsmul_mem habsG _)
    refine hXR0 hG ?_
    rw [hN, hF.valuePow_add _ (add_mem (nsmul_mem hM _) (nsmul_mem hCTG _)) _ (nsmul_mem habsG _),
      hF.valuePow_add _ (nsmul_mem hM _) _ (nsmul_mem hCTG _), xpow_nsmul hF hM, xpow_nsmul hF hCTG,
      xpow_nsmul hF habsG]
    exact (c.stageRing 0).mul_mem ((c.stageRing 0).mul_mem (pow_mem hEpM _) (pow_mem hEpCT _)) (pow_mem hEpabs _)

  have hBq : IsHenselianNormalSubring S (c.stageRing S.extendedTower.numBlocks) := by
    have h := (h7 S.extendedTower hT c hc).2 S.extendedTower.numBlocks le_rfl
    refine ⟨fun a ha => ?_, h.2.1, h.2.2.2.2.2.2.1⟩
    have := h.1 ha
    rw [towerTop_eq_Ka hS] at this; exact this
  have hlist : ∀ h ∈ Ch.requiredList, h ∈ R := by
    intro h hh
    have h1 := hCh.requiredConstants_spec.2 h hh (c.stageRing S.extendedTower.numBlocks) hBq hS0
    exact hL4.2 Ch.minScale Mv hCh.minScale_spec.1 hMvG (c.stageRing S.extendedTower.numBlocks) hBq (fun i => hRJ0 (hEpMi i)) h1
  have hscaled : ∀ h ∈ Ch.scaledListRaw, S.liftedMonomial Ch.scaleConstant * h ∈ R := fun h hh => hlist _ (Or.inr ⟨h, hh, rfl⟩)
  have hfpc : ∀ p j, S.liftedMonomial Ch.scaleConstant * Ch.derivCoordCoeffExpansion p j ∈ R := fun p j => hscaled _ (Or.inr (Or.inl ⟨p, j, rfl⟩))
  have haij : ∀ i j, S.liftedMonomial Ch.scaleConstant * Ch.derivParamLogCoeffExpansion i j ∈ R := fun i j =>
    hscaled _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩))))
  have heli : ∀ l i, S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionLinear l i ∈ R := fun l i =>
    hscaled _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, i, rfl⟩)))))))
  have helll : ∀ l l' l'', S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionQuadratic l l' l'' ∈ R := fun l l' l'' =>
    hscaled _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, l', l'', rfl⟩))))))))

  have hGe : ∀ (a b : ℕ) (m : ℤ), (a : ℝ) * M + b * CT + (2 * S.dim * |s0| + m * s0) ∈ divisibleValueGroup S.residueField := by
    intro a b m
    have h2 : (2 : ℝ) * S.dim * |s0| = (2 * S.dim : ℕ) • |s0| := by rw [nsmul_eq_mul]; push_cast; ring
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, h2, ← zsmul_eq_mul]
    exact add_mem (add_mem (nsmul_mem hM _) (nsmul_mem hCTG _)) (add_mem (nsmul_mem habsG _) (zsmul_mem hs0 _))
  have hXX : ∀ {a b d f : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → d ∈ divisibleValueGroup S.residueField → f ∈ divisibleValueGroup S.residueField →
      a + b = d + f → S.liftedMonomial a * S.liftedMonomial b = S.liftedMonomial d * S.liftedMonomial f := by
    intro a b d f ha hb hd hf h
    rw [← DerivationFormula.X_add hS hL1 ha hb, h, DerivationFormula.X_add hS hL1 hd hf]
  have hpos := blockPosition_le hS
  have hMvf : ∀ i, Mv i = M + (if (i : ℕ) < S.numRoots then 1 else 0) * M + S.blockPosition i * s0 := scaleExponent_eq hS s0 M
  have hωR : ∀ j, S.scaledParam Mv j ∈ R := fun j => DerivationFormula.omega_mem_R c Mv j
  have hnMC2 : -(M - C2) ∈ divisibleValueGroup S.residueField := neg_mem hMC2
  have hratR : ∀ q : ℚ, (q : E) ∈ R := fun q => by
    rw [← map_ratCast (algebraMap k E) q]; exact R.algebraMap_mem _
  have hmpos : ∀ j : Fin S.dim, |((S.blockPosition j : ℤ))| ≤ 2 * S.dim := by
    intro j; rw [abs_of_nonneg (by positivity)]; have := hpos j; omega

  have T1 : ∀ (j : Fin S.dim) (s : E), S.liftedMonomial Ch.scaleConstant * s ∈ R → S.liftedMonomial (-(M - C2)) * (S.regularParams j * s) ∈ R := by
    intro j s hs
    set a : ℕ := if (j : ℕ) < S.numRoots then 1 else 0
    have hx := hXR a 1 (S.blockPosition j) (hmpos j)
    have hE : S.liftedMonomial (-(M - C2)) * S.liftedMonomial (Mv j) =
        S.liftedMonomial ((a : ℝ) * M + ((1 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((S.blockPosition j : ℤ) : ℝ) * s0)) * S.liftedMonomial Ch.scaleConstant := by
      refine hXX hnMC2 (hMvG j) (hGe _ _ _) hCG ?_
      rw [hC2def, hMvf j]; unfold errorExponent
      simp only [a]; split_ifs <;> push_cast <;> ring
    rw [n_eq_X_mul_omega hS hL1 hDer hMvG j]
    have : S.liftedMonomial (-(M - C2)) * (S.liftedMonomial (Mv j) * S.scaledParam Mv j * s) =
        S.liftedMonomial ((a : ℝ) * M + ((1 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((S.blockPosition j : ℤ) : ℝ) * s0)) * S.scaledParam Mv j *
          (S.liftedMonomial Ch.scaleConstant * s) := by linear_combination (S.scaledParam Mv j * s) * hE
    rw [this]
    exact R.mul_mem (R.mul_mem hx (hωR j)) hs

  have T0 : ∀ (j : Fin S.dim) (s : E), S.liftedMonomial Ch.scaleConstant * s ∈ R → S.liftedMonomial (-(M - C2)) * (S.regularParams j * s) * S.liftedMonomial (-CT) ∈ R := by
    intro j s hs
    set a : ℕ := if (j : ℕ) < S.numRoots then 1 else 0
    have hx := hXR a 0 (S.blockPosition j) (hmpos j)
    have hE : S.liftedMonomial (-(M - C2)) * S.liftedMonomial (Mv j) * S.liftedMonomial (-CT) =
        S.liftedMonomial ((a : ℝ) * M + ((0 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((S.blockPosition j : ℤ) : ℝ) * s0)) * S.liftedMonomial Ch.scaleConstant := by
      refine liftedMonomial_mul_mul_eq hS hL1 hnMC2 (hMvG j) (neg_mem hCTG) (hGe _ _ _) hCG ?_
      rw [hC2def, hMvf j]; unfold errorExponent
      simp only [a]; split_ifs <;> push_cast <;> ring
    rw [n_eq_X_mul_omega hS hL1 hDer hMvG j]
    have : S.liftedMonomial (-(M - C2)) * (S.liftedMonomial (Mv j) * S.scaledParam Mv j * s) * S.liftedMonomial (-CT) =
        S.liftedMonomial ((a : ℝ) * M + ((0 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((S.blockPosition j : ℤ) : ℝ) * s0)) * S.scaledParam Mv j *
          (S.liftedMonomial Ch.scaleConstant * s) := by linear_combination (S.scaledParam Mv j * s) * hE
    rw [this]
    exact R.mul_mem (R.mul_mem hx (hωR j)) hs

  have hGp : ∀ p, tauCoeffRemainder S p = ∑ j, S.regularParams j * Ch.derivCoordCoeffExpansion p j := fun p => by
    unfold tauCoeffRemainder; linear_combination hCh.derivCoordCoeff_expansion p
  have hSig : ∀ i, S.liftedMonomial (-(M - C2)) * remainderLogDerivSum S Mv i ∈ R := by
    intro i
    unfold remainderLogDerivSum
    rw [Finset.mul_sum]
    refine sum_mem fun p _ => ?_
    rw [← mul_assoc, hGp, Finset.mul_sum]
    exact R.mul_mem (sum_mem fun j _ => T1 j _ (hfpc p j)) (hratR _)

  set A : S.CoordIndex → E := fun p => S.liftedMonomial (-(M - C2)) * tauCoeffRemainder S p * S.liftedMonomial (-CT) with hAdef
  have hAR : ∀ p, A p ∈ R := by
    intro p
    simp only [hAdef]
    rw [hGp, Finset.mul_sum, Finset.sum_mul]
    exact sum_mem fun j _ => T0 j _ (hfpc p j)
  set B : Fin S.dim → E := fun i => S.liftedMonomial (-(M - C2)) * ((∑ j, S.regularParams j * Ch.derivParamLogCoeffExpansion i j) - remainderLogDerivSum S Mv i) with hBdef
  have hBR : ∀ i, B i ∈ R := by
    intro i
    simp only [hBdef]
    rw [mul_sub, Finset.mul_sum]
    exact R.sub_mem (sum_mem fun j _ => T1 j _ (haij i j)) (hSig i)
  have hClR : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-(M - C2)) * omegaCoeffRemainder S Ch Mv l ∈ R := by
    intro l hl
    rw [omegaCoeffRemainder_of_le hS hL1 hDer hMvG Ch hCh l hl, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine R.sub_mem (R.add_mem (sum_mem fun i _ => ?_) (sum_mem fun l' _ => ?_)) ?_
    · split_ifs with hi
      · have hx := hXR 0 1 (-(S.blockPosition l : ℤ)) (by rw [abs_neg]; exact hmpos l)
        have hE : S.liftedMonomial (-(M - C2)) * S.liftedMonomial (Mv i - Mv l) =
            S.liftedMonomial (((0 : ℕ) : ℝ) * M + ((1 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((-(S.blockPosition l : ℤ) : ℤ) : ℝ) * s0)) *
              S.liftedMonomial Ch.scaleConstant := by
          refine hXX hnMC2 (sub_mem (hMvG i) (hMvG l)) (hGe _ _ _) hCG ?_
          rw [hC2def, hMvf i, hMvf l, if_pos hi, if_neg (not_lt.2 hl), hS.blockPosition_eq_zero i hi]; unfold errorExponent
          push_cast; ring
        have : S.liftedMonomial (-(M - C2)) * (S.liftedMonomial (Mv i - Mv l) * S.scaledParam Mv i * Ch.derivParamExpansionLinear l i) =
            S.liftedMonomial (((0 : ℕ) : ℝ) * M + ((1 : ℕ) : ℝ) * CT + (2 * S.dim * |s0| + ((-(S.blockPosition l : ℤ) : ℤ) : ℝ) * s0)) *
              S.scaledParam Mv i * (S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionLinear l i) := by
          linear_combination (S.scaledParam Mv i * Ch.derivParamExpansionLinear l i) * hE
        rw [this]
        exact R.mul_mem (R.mul_mem hx (hωR i)) (heli l i)
      · rw [mul_zero]; exact R.zero_mem
    · rw [Finset.mul_sum]
      refine sum_mem fun l'' _ => ?_
      split_ifs with h2
      · have hm : |((S.blockPosition l' : ℤ) + S.blockPosition l'' - S.blockPosition l)| ≤ 2 * S.dim := by
          have := hpos l; have := hpos l'; have := hpos l''
          rw [abs_le]; constructor <;> omega
        have hx := hXR 0 1 ((S.blockPosition l' : ℤ) + S.blockPosition l'' - S.blockPosition l) hm
        have hE : S.liftedMonomial (-(M - C2)) * S.liftedMonomial (Mv l' + Mv l'' - Mv l) =
            S.liftedMonomial (((0 : ℕ) : ℝ) * M + ((1 : ℕ) : ℝ) * CT +
              (2 * S.dim * |s0| + (((S.blockPosition l' : ℤ) + S.blockPosition l'' - S.blockPosition l : ℤ) : ℝ) * s0)) * S.liftedMonomial Ch.scaleConstant := by
          refine hXX hnMC2 (sub_mem (add_mem (hMvG l') (hMvG l'')) (hMvG l)) (hGe _ _ _) hCG ?_
          rw [hC2def, hMvf l, hMvf l', hMvf l'', if_neg (not_lt.2 hl), if_neg (not_lt.2 h2.1),
            if_neg (not_lt.2 h2.2)]
          unfold errorExponent
          push_cast; ring
        have : S.liftedMonomial (-(M - C2)) * (S.liftedMonomial (Mv l' + Mv l'' - Mv l) * (S.scaledParam Mv l' * S.scaledParam Mv l'') *
            Ch.derivParamExpansionQuadratic l l' l'') =
            S.liftedMonomial (((0 : ℕ) : ℝ) * M + ((1 : ℕ) : ℝ) * CT +
              (2 * S.dim * |s0| + (((S.blockPosition l' : ℤ) + S.blockPosition l'' - S.blockPosition l : ℤ) : ℝ) * s0)) *
              (S.scaledParam Mv l' * S.scaledParam Mv l'') * (S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionQuadratic l l' l'') := by
          linear_combination (S.scaledParam Mv l' * S.scaledParam Mv l'' * Ch.derivParamExpansionQuadratic l l' l'') * hE
        rw [this]
        exact R.mul_mem (R.mul_mem hx (R.mul_mem (hωR l') (hωR l''))) (helll l l' l'')
      · rw [mul_zero]; exact R.zero_mem
    · rw [mul_left_comm]; exact R.mul_mem (hωR l) (hSig l)

  obtain ⟨-, -, hL5c⟩ := (hL5 Cq hCq).2 c hc
  have hθ := hL5c hReq hEpCT (fun p => hEpq p)
  choose θ hθL hθv using hθ
  set V : Derivation k E E := (∑ p, A p • (S.liftedMonomial CT • S.coordDerivationScaled Mv p)) +
    ∑ i : Fin S.dim, (if (i : ℕ) < S.numRoots then B i • (S.scaledParam Mv i • S.scaledParamDerivation Mv i)
      else (S.liftedMonomial (-(M - C2)) * omegaCoeffRemainder S Ch Mv i) • S.scaledParamDerivation Mv i) with hVdef
  refine ⟨V, ?_, ?_⟩
  · refine DerivationFormula.add_mem_logDerivations (DerivationFormula.sum_mem_logDerivations _ _ fun p _ => DerivationFormula.smul_mem_logDerivations (hAR p)
      (X_smul_coordDerivationScaled_mem_chartLogDerivations hS hL1 hDer h7 hD5 hc hMvG hMvL hCTG p (θ p) (hθL p) (hθv p))) (DerivationFormula.sum_mem_logDerivations _ _ fun i _ => ?_)
    split_ifs with hi
    · exact DerivationFormula.smul_mem_logDerivations (hBR i) (omega_smul_scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7 hD5 hc hMvG hMvL i hi)
    · exact DerivationFormula.smul_mem_logDerivations (hClR i (not_lt.1 hi)) (scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7 hD5 hc hMvG hMvL i (not_lt.1 hi))
  · have hX1 : S.liftedMonomial (M - C2) * S.liftedMonomial (-(M - C2)) = 1 := by
      rw [DerivationFormula.X_neg hS hL1 hMC2]; exact mul_inv_cancel₀ (DerivationFormula.X_ne_zero hS hL1 hMC2)
    have hX2 : S.liftedMonomial (-CT) * S.liftedMonomial CT = 1 := by
      rw [DerivationFormula.X_neg hS hL1 hCTG]; exact inv_mul_cancel₀ (DerivationFormula.X_ne_zero hS hL1 hCTG)
    rw [normalizedDerivation_sub_normalizedDerivationPrincipalPart_eq hS hL1 hDer Ch s0 M hMvG, hVdef, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      simp only [hAdef]
      linear_combination (-(tauCoeffRemainder S p)) * (S.liftedMonomial (-CT) * S.liftedMonomial CT) * hX1 - tauCoeffRemainder S p * hX2
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [smul_smul, smul_smul]
        congr 1
        simp only [hBdef]
        rw [omegaCoeffRemainder_of_lt hS hL1 hDer hMvG Ch hCh i hi]
        linear_combination (-(S.scaledParam Mv i * ((∑ j, S.regularParams j * Ch.derivParamLogCoeffExpansion i j) - remainderLogDerivSum S Mv i))) * hX1
      · rw [smul_smul]
        congr 1
        linear_combination (-(omegaCoeffRemainder S Ch Mv i)) * hX1

end Foliation.Curves.LocalToGlobal
