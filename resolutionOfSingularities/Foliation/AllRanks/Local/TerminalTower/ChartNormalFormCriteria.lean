import Foliation.AllRanks.Local.TerminalTower.StarFormulaInChart
import Foliation.Curves.Local.ThickTowers.LowPartCoefficients
import Foliation.Curves.Local.ThickTowers.GoodnessOfRescaledDerivation

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivation_xpow_eq_sum_mul_xpow [CharZero Ω] (hF : F.IsMonomialFrame) (Dp : Derivation k Ω Ω) (abar : Fin F.valueRank → Ω)
    (hx : ∀ i, Dp (F.valueCoord i) = abar i * F.valueCoord i) (cq : Fin F.valueRank → ℚ) :
    Dp (F.valuePow (∑ j, (cq j : ℝ) * addValReal (F.valueCoord j))) =
      (∑ j, (cq j : Ω) * abar j) * F.valuePow (∑ j, (cq j : ℝ) * addValReal (F.valueCoord j)) := by
  let Q : ℝ → Ω → Prop := fun a β => a ∈ divisibleValueGroup K ∧ Dp (F.valuePow a) = β * F.valuePow a
  have Qadd : ∀ a b α β, Q a α → Q b β → Q (a + b) (α + β) := by
    rintro a b α β ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨add_mem ha hb, ?_⟩
    rw [hF.valuePow_add a ha b hb, Derivation.leibniz, ea, eb, smul_eq_mul, smul_eq_mul]; ring
  have Qneg : ∀ a α, Q a α → Q (-a) (-α) := by
    rintro a α ⟨ha, ea⟩
    refine ⟨neg_mem ha, ?_⟩
    have hne := hF.valuePow_ne_zero a ha
    rw [xpow_neg hF ha, Derivation.leibniz_inv, ea, smul_eq_mul]
    field_simp
  have Q0 : Q 0 0 := by
    refine ⟨zero_mem _, ?_⟩
    rw [frame_xpow_zero hF, Derivation.map_one_eq_zero, zero_mul]
  have Qz : ∀ a α, Q a α → ∀ n : ℤ, Q (n • a) ((n : Ω) * α) := by
    intro a α hQa n
    induction n using Int.induction_on with
    | zero => simpa using Q0
    | succ n ih =>
      have h := Qadd _ _ _ _ ih hQa
      have e1 : ((n : ℤ) + 1) • a = (n : ℤ) • a + a := by rw [add_smul, one_smul]
      have e2 : ((((n : ℤ) + 1 : ℤ)) : Ω) * α = (((n : ℤ) : ℤ) : Ω) * α + α := by push_cast; ring
      rw [e1, e2]; exact h
    | pred n ih =>
      have h := Qadd _ _ _ _ ih (Qneg _ _ hQa)
      have e1 : (-(n : ℤ) - 1) • a = (-(n : ℤ)) • a + -a := by rw [sub_smul, one_smul, sub_eq_add_neg]
      have e2 : (((-(n : ℤ) - 1 : ℤ)) : Ω) * α = (((-(n : ℤ)) : ℤ) : Ω) * α + -α := by push_cast; ring
      rw [e1, e2]; exact h
  have Qdiv : ∀ b β, b ∈ divisibleValueGroup K → ∀ d : ℕ, 0 < d → Q (d • b) ((d : Ω) * β) → Q b β := by
    rintro b β hb d hd ⟨-, e⟩
    refine ⟨hb, ?_⟩
    have hz := hF.valuePow_ne_zero b hb
    rw [xpow_nsmul hF hb] at e
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel] at e
    have hd0 : ((m + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzm : F.valuePow b ^ m ≠ 0 := pow_ne_zero _ hz
    rw [nsmul_eq_mul, smul_eq_mul, pow_succ] at e
    have e' : F.valuePow b ^ m * (((m + 1 : ℕ) : Ω) * Dp (F.valuePow b)) =
        F.valuePow b ^ m * (((m + 1 : ℕ) : Ω) * (β * F.valuePow b)) := by
      linear_combination e
    have := mul_left_cancel₀ hzm e'
    exact mul_left_cancel₀ hd0 this
  have Qj : ∀ j, Q ((cq j : ℝ) * addValReal (F.valueCoord j)) ((cq j : Ω) * abar j) := by
    intro j
    have hv : addValReal (F.valueCoord j) ∈ divisibleValueGroup K := addValReal_x_mem_divisibleValueGroup hF j
    have h1 : Q (addValReal (F.valueCoord j)) (abar j) := ⟨hv, by rw [hF.valuePow_valueCoord j]; exact hx j⟩
    set a := cq j
    have hb : (a : ℝ) * addValReal (F.valueCoord j) ∈ divisibleValueGroup K := by
      have := Submodule.smul_mem (divisibleValueGroup K) a hv
      rwa [Rat.smul_def] at this
    apply Qdiv _ _ hb a.den a.den_pos
    have e1 : a.den • ((a : ℝ) * addValReal (F.valueCoord j)) = (a.num : ℤ) • addValReal (F.valueCoord j) := by
      rw [nsmul_eq_mul, zsmul_eq_mul]
      have h1 : (a.den : ℝ) * (a : ℝ) = a.num := by rw [Rat.cast_def]; field_simp
      rw [← mul_assoc, h1]
    have e2 : ((a.den : ℕ) : Ω) * ((a : Ω) * abar j) = ((a.num : ℤ) : Ω) * abar j := by
      have h1 : ((a.den : ℕ) : Ω) * (a : Ω) = a.num := by
        rw [Rat.cast_def]; field_simp
      rw [← mul_assoc, h1]
    rw [e1, e2]
    exact Qz _ _ h1 a.num
  have key : ∀ s : Finset (Fin F.valueRank), Q (∑ j ∈ s, (cq j : ℝ) * addValReal (F.valueCoord j)) (∑ j ∈ s, (cq j : Ω) * abar j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Q0
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact Qadd _ _ _ _ (Qj a) ih
  exact (key univ).2

end Foliation.AllRanks.Local.TerminalTower

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem chartNormalForm_of_splitting [CharZero Ω] (hF : F.IsMonomialFrame) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
    {T : BlockTower Ω} (hT : T.IsBlockTower F) (hThick : T.IsThick F) {c : TowerChart F T} (hc : c.IsTowerChart)
    {ρ : ℕ} (gam : Fin ρ → ℝ) (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω) (i : Fin ρ)
    (hgam : gam i ∈ c.lattice)
    (Dp : Derivation k Ω Ω) (hLJ : ∀ a ∈ T.stageField F T.numBlocks, Dp a ∈ T.stageField F T.numBlocks)
    (hx : ∀ l, Dp (F.valueCoord l) = abar i l * F.valueCoord l) (ht : ∀ q, Dp (F.residueCoord q) = bbar i q)
    (hQ6a : ∀ l, abar i l ∈ c.residueField) (hQ6 : ∀ q, bbar i q ∈ c.residueField)
    (hu : ∀ p, Dp (c.normalizedCoord p) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks))
    (c0 : TowerChart F T) (hc0 : c0.IsTowerChart)
    (hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) (hlat : c0.lattice ≤ c.lattice) (hkap : c0.residueField ≤ c.residueField)
    (Dsh Dlow : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hsplit : ∀ h, ((Dsh h : T.stageField F T.numBlocks) : Ω) = Dlow h + Dp h)
    {N : ℝ} (hN : N ∈ c.lattice)
    (hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff hT hc0 hCF hB Dlow e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hm : F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - 0) ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    ChartNormalForm gam abar bbar c i Dsh := by
  classical
  set γ : ℝ := 0 with hγdef
  have hγ : γ ∈ c.lattice := zero_mem _
  set θ := restrictDerivation (T.stageField F T.numBlocks) Dp with hθdef
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = Dp s := fun s => restrictDerivation_apply hLJ s
  have hα : ∀ l, ∃ α ∈ c.residueField, Dp (c.monomial l) = α * c.monomial l := fun l =>
    exists_logDeriv_mem_of_derivation_xpow hF Dp c.residueField (abar i) hQ6a hx _ (hc.isBaseChart.exponent_mem l)
  have hθL : θ ∈ c.logDerivations := by
    refine mem_lam_of_values_mem hT hc hCF hB hF hCF.logDerivations_free θ (fun l => ?_) (fun j => ?_) (fun p => ?_)
    · obtain ⟨α, hαk, hαe⟩ := hα l
      exact ⟨α, mem_R_of_mem_kap hT hc hCF le_rfl hαk, by rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [hαe]; ring⟩
    · rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [ht]; exact mem_R_of_mem_kap hT hc hCF le_rfl (hQ6 j)
    · rw [hθ]; exact (hu p).1

  set σ := ∑ p, (c.radius p - c0.radius p) with hσdef
  have hL10 := hCF.logDerivations_free
  have hσL : σ ∈ c.lattice := sum_mem fun p _ => sub_mem (hc.radius_mem_lattice p) (hlat (hc0.radius_mem_lattice p))
  have L13 := hCF.lattice_change_of_chart T hT hThick c0 c hc0 hc hu0 hlat hkap
  obtain ⟨sσ, hsσ, hsσL⟩ := L13.2.2.2.2.1
  let rL : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks := fun e => ⟨_, mem_L_top_of_mem_R_top hT hc hCF (hQ5 e)⟩
  let W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := ∑ e, rL e • (sσ • c0.basisDerivation e)
  have hWL : W ∈ c.logDerivations := sum_mem_lam hT hc hCF hB _ _ fun e _ => smul_mem_lam hT hc hCF hB (hsσL e) _ (hQ5 e)
  have hdec := eq_sum_basisCoeff_smul_basisDerivation hT hc0 hCF hB hF hL10 Dlow
  have hlow : ∀ h, F.valuePow (-γ) * ((Dlow h : T.stageField F T.numBlocks) : Ω) =
      F.valuePow (N - σ - γ) * ((W h : T.stageField F T.numBlocks) : Ω) := by
    intro h
    conv_lhs => rw [hdec]
    simp only [W]
    rw [derivation_finset_sum_smul_apply hT hc0 hCF hB hF, derivation_finset_sum_smul_apply hT hc hCF hB hF]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, rL, hsσ]
    have e1 : F.valuePow (N - σ - γ) * F.valuePow (-N) * F.valuePow σ = F.valuePow (-γ) := by
      rw [← xpow_add_of_mem_lat hc hF (sub_mem (sub_mem hN hσL) hγ) (neg_mem hN),
        ← xpow_add_of_mem_lat hc hF (add_mem (sub_mem (sub_mem hN hσL) hγ) (neg_mem hN)) hσL]
      congr 1; ring
    rw [← e1]; ring
  have hx0 : F.valuePow (-γ) = 1 := by rw [hγdef, neg_zero]; exact frame_xpow_zero hF
  have hlow' : ∀ h, ((Dlow h : T.stageField F T.numBlocks) : Ω) = F.valuePow (N - σ - 0) * ((W h : T.stageField F T.numBlocks) : Ω) := by
    intro h; have := hlow h; rw [hx0, one_mul] at this; exact this
  have hmJ : F.valuePow (N - σ - 0) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm
  have hxR : F.valuePow (N - σ - 0) ∈ c.stageRing T.numBlocks := hmJ.1
  let xgL : T.stageField F T.numBlocks := ⟨F.valuePow (N - σ - 0), mem_L_top_of_mem_R_top hT hc hCF hxR⟩
  have hDeq : Dsh = θ + xgL • W := by
    ext h
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_add,
      IntermediateField.coe_mul, xgL]
    rw [hsplit, hlow', hθ]; ring
  refine ⟨hgam, ?_, fun p s hs => ?_, fun l s hs => ?_, fun q s hs => ?_⟩
  · rw [hDeq]; exact add_mem_lam hT hc hCF hB hθL (smul_mem_lam hT hc hCF hB hWL xgL hxR)
  · rw [hsplit, hlow', hs]
    have hW : ((W s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := hWL.1 s (by rw [hs]; exact u_mem_R_top hT hc hCF p)
    rw [← hs]
    refine add_mem_normLtOneInSubalgebra_R_top hT hc hCF ?_ ?_
    · rw [mul_comm]; exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF hW hmJ
    · rw [hs]; exact hu p
  ·
    obtain ⟨cq, hcq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (hF.valueCoord_span _ (hc.isBaseChart.exponent_mem l))
    have hγl : c.toBaseChart.exponent l = ∑ j, (cq j : ℝ) * addValReal (F.valueCoord j) := by
      rw [← hcq]; simp [Rat.smul_def]
    have hxl : c.monomial l = F.valuePow (∑ j, (cq j : ℝ) * addValReal (F.valueCoord j)) := by
      show F.valuePow (c.toBaseChart.exponent l) = _; rw [hγl]
    have hlog := derivation_xpow_eq_sum_mul_xpow hF Dp (abar i) hx cq
    rw [← hxl] at hlog
    have hne : c.monomial l ≠ 0 := hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem l)
    have hαk : (∑ j, (cq j : Ω) * abar i j) ∈ c.residueField :=
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem _ _) (hQ6a j)
    refine ⟨cq, hγl, hαk, ?_⟩
    obtain ⟨g', hg'R, hg'⟩ := hWL.2 l s hs
    have e : ((Dsh s : T.stageField F T.numBlocks) : Ω) / s - ∑ j, (cq j : Ω) * abar i j = F.valuePow (N - σ - 0) * g' := by
      rw [hsplit, hlow', hg', hs, hlog]
      field_simp
      ring
    rw [e, mul_comm]; exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF hg'R hmJ
  · refine ⟨hQ6 q, ?_⟩
    have hW : ((W s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks :=
      hWL.1 s (by rw [hs]; exact mem_R_of_mem_kap hT hc hCF le_rfl (frame_t_mem_kap hc hF q))
    rw [hsplit, hlow', hs, ht, add_sub_cancel_right, mul_comm]
    exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF hW hmJ

end Foliation.AllRanks.Local.TerminalTower

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem le_nu_coeff_lowPartNoTie_of_close (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) {T : BlockTower Ω} (hT : T.IsMaximalThick F)
    (R0 : TowerChart F T) (hR0 : R0.IsTowerChart) (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω) (E : Derivation k Ω Ω)
    (τ : ℝ) (hx : ∀ l, ‖E (F.valueCoord l) / F.valueCoord l - abar l‖ ≤ Real.exp (-τ))
    (ht : ∀ j, ‖E (F.residueCoord j) - bbar j‖ ≤ Real.exp (-τ)) :
    ∀ e, ((τ : ℝ) : EReal) ≤
      addVal ((basisCoeff hT.1 hR0 hC hO.tower_basic_facts (restrictDerivation (T.stageField F T.numBlocks) (lowPartNoTie R0 abar bbar E)) e : T.stageField F T.numBlocks) : Ω) := by
  have := charZero_of_std hStd
  have : CharZero k := hStd.1.1
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hL10 := hC.logDerivations_free
  have hL15 := hO.maxThickTower_facts
  have hxdx : ∀ l, natLogDerivX R0 l = natLogDerivXComb hF R0 l := natLogDerivX_eq_natLogDerivXComb hF hL10 hL15 hB hT R0 hR0
  have hbk := basisDerivationExtension_coord hL10 hL15 hB hT R0 hR0
  have hpos : (0 : ℝ) ≤ Real.exp (-τ) := (Real.exp_pos _).le
  intro e
  refine le_nu_cf_restrictDerivation_of_forall_le hT.1 hR0 hC hO.tower_basic_facts _ _ (fun e => ?_) e
  rw [coe_le_nu_iff_norm_le]
  have hsplit : lowPartNoTie R0 abar bbar E (R0.coord e) =
      ∑ l, (E (F.valueCoord l) / F.valueCoord l - abar l) * natLogDerivXComb hF R0 l (R0.coord e) +
        ∑ j, (E (F.residueCoord j) - bbar j) * basisDerivationExtension R0 (.inr (.inl j)) (R0.coord e) := by
    unfold lowPartNoTie
    rw [Derivation.add_apply, derivation_sum_smul_apply, derivation_sum_smul_apply]
    simp only [hxdx]
  rw [hsplit]
  rcases e with m | j | p
  · have hxm : R0.monomial m ≠ 0 := hF.valuePow_ne_zero _ (hR0.isBaseChart.exponent_mem m)
    have hn : chartNormalizer R0 (.inl m) = R0.monomial m := by simp [chartNormalizer, TowerChart.coord]
    have h2 : ∀ j, basisDerivationExtension R0 (.inr (.inl j)) (R0.coord (.inl m)) = 0 := fun j => by
      rw [hbk, if_neg (by simp)]
    have h3 : ∀ l, natLogDerivXComb hF R0 l (R0.coord (.inl m)) =
        ((valuationCoordX hF l (R0.toBaseChart.exponent m) : ℚ) : Ω) * R0.monomial m :=
      fun l => natLogDerivXComb_coord_inl hF hL10 hL15 hB hT R0 hR0 l m
    simp only [h2, h3, mul_zero, Finset.sum_const_zero, add_zero, hn, Finset.sum_div]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun l _ => ?_
    rw [mul_div_assoc, mul_div_assoc, div_self hxm, mul_one, norm_mul]
    calc ‖E (F.valueCoord l) / F.valueCoord l - abar l‖ * ‖((valuationCoordX hF l (R0.toBaseChart.exponent m) : ℚ) : Ω)‖
        ≤ ‖E (F.valueCoord l) / F.valueCoord l - abar l‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_ratCast_le hset _) (norm_nonneg _)
      _ ≤ Real.exp (-τ) := by rw [mul_one]; exact hx l
  · have hn : chartNormalizer R0 (.inr (.inl j)) = 1 := by simp [chartNormalizer]
    have h1 : ∀ l, natLogDerivXComb hF R0 l (R0.coord (.inr (.inl j))) = 0 :=
      fun l => natLogDerivXComb_coord_inr hF hL10 hL15 hB hT R0 hR0 l (.inl j)
    have h2 : ∀ j', basisDerivationExtension R0 (.inr (.inl j')) (R0.coord (.inr (.inl j))) =
        if j' = j then 1 else 0 := fun j' => by
      rw [hbk]
      by_cases hj : j' = j
      · subst hj; rw [if_pos rfl, if_pos rfl, hn]
      · rw [if_neg (by simpa using hj), if_neg hj]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_add, hn, div_one, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact ht j
  · have h1 : ∀ l, natLogDerivXComb hF R0 l (R0.coord (.inr (.inr p))) = 0 :=
      fun l => natLogDerivXComb_coord_inr hF hL10 hL15 hB hT R0 hR0 l (.inr p)
    have h2 : ∀ j', basisDerivationExtension R0 (.inr (.inl j')) (R0.coord (.inr (.inr p))) = 0 := fun j' => by
      rw [hbk, if_neg (by simp)]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, zero_div, norm_zero]
    exact hpos

end Foliation.AllRanks.Local.TerminalTower
