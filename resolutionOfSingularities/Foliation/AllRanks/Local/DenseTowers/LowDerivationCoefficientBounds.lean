import Foliation.Curves.Local.ThickTowers.LowPartCoefficients
import Foliation.AllRanks.Local.DenseTowers.ChartSplittingComposed
import Foliation.Curves.Local.ThickTowers.ChartDerivationLattice

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers
noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Gen
variable {T : BlockTower Ω} (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F)
  (hB : TowerFieldsBasicFacts K F)

theorem basisCoeff_restrictDerivation_eq (θ : Derivation k Ω Ω) (hθ : ∀ a ∈ T.stageField F T.numBlocks, θ a ∈ T.stageField F T.numBlocks)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    ((basisCoeff hT hc hCF hB (restrictDerivation (T.stageField F T.numBlocks) θ) e : T.stageField F T.numBlocks) : Ω) = θ (c.coord e) / chartNormalizer c e := by
  rw [basisCoeff, IntermediateField.coe_div, restrictDerivation_apply hθ]
  congr 1
  unfold basisNormalizer chartNormalizer
  split_ifs <;> rfl

theorem le_nu_basisCoeff_restrictDerivation (θ : Derivation k Ω Ω) (b : ℝ)
    (h : ∀ e, (b : EReal) ≤ addVal (θ (c.coord e) / chartNormalizer c e)) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    (b : EReal) ≤ addVal ((basisCoeff hT hc hCF hB (restrictDerivation (T.stageField F T.numBlocks) θ) e : T.stageField F T.numBlocks) : Ω) := by
  classical
  by_cases hθ : ∀ a ∈ T.stageField F T.numBlocks, θ a ∈ T.stageField F T.numBlocks
  · rw [basisCoeff_restrictDerivation_eq hT hc hCF hB θ hθ]; exact h e
  · have h0 : restrictDerivation (T.stageField F T.numBlocks) θ = 0 := by unfold restrictDerivation; rw [dif_neg hθ]
    rw [h0]
    simp only [basisCoeff, Derivation.zero_apply, zero_div, IntermediateField.coe_zero, nu_zero_eq_top]
    exact le_top

end Gen

variable {D : Derivation k Ω Ω}

theorem lowDerivation_coeff_bound_of_tieLength_pos (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (A : AdaptedTowerData F D) (hi : 0 < A.tieLength) (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)))
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (η₀ : ℝ) (hη : R0.totalGap = (η₀ : EReal))
    (hητ : η₀ < A.τ / 4) :
    ∀ e, ((A.φ + A.τ : ℝ) : EReal) ≤
      addVal ((basisCoeff A.maxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField (lowPartTie R0 A.tieLength (boundedExtension A Dsh))) e :
            A.topField) : Ω) := by
  have := charZero_of_std hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hL10 := hC.logDerivations_free
  have hL14 := hC.monomial_phi_bounds
  have hL15 := hO.maxThickTower_facts
  have hm : A.tieLength - 1 ≤ A.tower.numBlocks := by have := A.tieLength_le; omega
  obtain ⟨-, -, -, -, hE⟩ := boundedExtension_spec hL15 A Dsh hDsh
  set E := boundedExtension A Dsh with hEdef
  have H := A.splittingHypothesesAdjoin_of_tieLength_pos hi hF hO.valueGroup_facts hB hC.truncations_regularLocal hC.exists_chart_meeting_requirements hL10 hL14 hL15
  set F0 := AlgebraicSplitFrame.ofChartOver hF R0 A.maxThick hR0 hL10 hL14 hL15 hB η₀ hη (A.tieLength - 1) hm
    (A.tower.stageField F (A.tieLength - 1)) rfl with hF0
  have hF0η : F0.η < A.τ / 4 := hητ
  have hco := (splitting_conditions_of_tieLength_pos hStd A H F0 hF0η E hE).1
  have hlow : lowPartTie R0 A.tieLength E = lowComponent F0 E :=
    lowPartTie_eq_splitFrameLowAt hF R0 A.maxThick hR0 hL10 hL14 hL15 hB η₀ hη A.tieLength hm _ rfl E
  intro e
  refine le_nu_basisCoeff_restrictDerivation A.maxThick.1 hR0 hC hO.tower_basic_facts _ _ (fun e => ?_) e
  rw [hlow]
  have hξ : R0.coord e = F0.ξ e := rfl
  have hn : chartNormalizer R0 e = F0.normalizer e := rfl
  rw [hξ, hn]
  by_cases he : e ∈ F0.lowIndices
  · rw [lowComponent, frameCombination_coord _ _ _ he, mul_div_cancel_right₀ _ (F0.normalizer_ne_zero e)]
    exact hco e he
  · have h0 : lowComponent F0 E (F0.ξ e) = 0 := by
      rw [lowComponent, frameCombination_apply]
      exact Finset.sum_eq_zero fun p hp => by
        rw [F0.apply_coord_of_ne p e (fun h => he (h ▸ hp)), mul_zero]
    rw [h0, zero_div, nu_zero_eq_top]
    exact le_top

theorem lowDerivation_coeff_bound_of_tieLength_eq_zero (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (A : AdaptedTowerData F D) (hi : A.tieLength = 0) (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)))
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (η₀ : ℝ) (hη : R0.totalGap = (η₀ : EReal))
    (hητ : η₀ < A.τ / 4) :
    ∀ e, ((A.φ + A.τ : ℝ) : EReal) ≤
      addVal ((basisCoeff A.maxThick.1 hR0 hC hO.tower_basic_facts
            (restrictDerivation A.topField (lowPartNoTie R0 A.xResidue A.tResidue (boundedExtension A Dsh))) e : A.topField) : Ω) := by
  have := charZero_of_std hStd
  have : CharZero k := hStd.1.1
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hL10 := hC.logDerivations_free
  have hL14 := hC.monomial_phi_bounds
  have hL15 := hO.maxThickTower_facts
  obtain ⟨-, -, -, -, hE⟩ := boundedExtension_spec hL15 A Dsh hDsh
  set E := boundedExtension A Dsh with hEdef
  have H := A.splittingHypothesesBase_of_tieLength_eq_zero hi hF
  set F0 := BaseDualFrame.ofChart hF hL10 hL15 hB A.maxThick R0 hR0 hset hL14 η₀ hη with hF0
  have hF0η : F0.η < A.τ / 4 := hητ
  have hco := (splitting_conditions_of_tieLength_eq_zero hStd A H F0 hF0η E hE).1
  have hx : ∀ l, ‖E (F.valueCoord l) / F.valueCoord l - A.xResidue l‖ ≤ Real.exp (-(A.φ + A.τ)) :=
    fun l => coe_le_nu_iff_norm_le.mp (hco (.inl l))
  have ht : ∀ j, ‖E (F.residueCoord j) - A.tResidue j‖ ≤ Real.exp (-(A.φ + A.τ)) := fun j => by
    have h := coe_le_nu_iff_norm_le.mp (hco (.inr j))
    have e1 : E (F0.ξ (.inr j)) / F0.normalizer (.inr j) - Sum.elim A.xResidue A.tResidue (.inr j) = E (F.residueCoord j) - A.tResidue j := by
      show E (F.residueCoord j) / 1 - A.tResidue j = _
      rw [div_one]
    rwa [e1] at h
  have hxdx : ∀ l, natLogDerivX R0 l = natLogDerivXComb hF R0 l := natLogDerivX_eq_natLogDerivXComb hF hL10 hL15 hB A.maxThick R0 hR0
  have hbk := basisDerivationExtension_coord hL10 hL15 hB A.maxThick R0 hR0
  have hpos : (0 : ℝ) ≤ Real.exp (-(A.φ + A.τ)) := (Real.exp_pos _).le
  intro e
  refine le_nu_basisCoeff_restrictDerivation A.maxThick.1 hR0 hC hO.tower_basic_facts _ _ (fun e => ?_) e
  rw [coe_le_nu_iff_norm_le]
  have hsplit : lowPartNoTie R0 A.xResidue A.tResidue E (R0.coord e) =
      ∑ l, (E (F.valueCoord l) / F.valueCoord l - A.xResidue l) * natLogDerivXComb hF R0 l (R0.coord e) +
        ∑ j, (E (F.residueCoord j) - A.tResidue j) * basisDerivationExtension R0 (.inr (.inl j)) (R0.coord e) := by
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
      fun l => natLogDerivXComb_coord_inl hF hL10 hL15 hB A.maxThick R0 hR0 l m
    simp only [h2, h3, mul_zero, Finset.sum_const_zero, add_zero, hn, Finset.sum_div]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun l _ => ?_
    rw [mul_div_assoc, mul_div_assoc, div_self hxm, mul_one, norm_mul]
    calc ‖E (F.valueCoord l) / F.valueCoord l - A.xResidue l‖ * ‖((valuationCoordX hF l (R0.toBaseChart.exponent m) : ℚ) : Ω)‖
        ≤ ‖E (F.valueCoord l) / F.valueCoord l - A.xResidue l‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_ratCast_le hset _) (norm_nonneg _)
      _ ≤ Real.exp (-(A.φ + A.τ)) := by rw [mul_one]; exact hx l
  · have hn : chartNormalizer R0 (.inr (.inl j)) = 1 := by simp [chartNormalizer]
    have h1 : ∀ l, natLogDerivXComb hF R0 l (R0.coord (.inr (.inl j))) = 0 :=
      fun l => natLogDerivXComb_coord_inr hF hL10 hL15 hB A.maxThick R0 hR0 l (.inl j)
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
      fun l => natLogDerivXComb_coord_inr hF hL10 hL15 hB A.maxThick R0 hR0 l (.inr p)
    have h2 : ∀ j', basisDerivationExtension R0 (.inr (.inl j')) (R0.coord (.inr (.inr p))) = 0 := fun j' => by
      rw [hbk, if_neg (by simp)]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, zero_div, norm_zero]
    exact hpos

end

end Foliation.AllRanks.Local.DenseTowers
