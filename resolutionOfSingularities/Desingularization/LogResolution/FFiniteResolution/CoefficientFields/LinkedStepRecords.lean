import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootCountInDisc
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
open scoped NNReal IntermediateField
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootCount Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def IsDominantTermLink (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (S1 : CoordinateChart p w rc.κ1 rc.l1)
    (Ψζ psc : ℕ → Ω) (J j0 : ℕ) (s : ℤ) : Prop :=
  rc.S1 = some S1 ∧ IsTruncatedTaylorCoeffs w σ rc psc J j0 ∧
  (∀ t, Ψζ t ∈ adicCompletion w S1.ambientSubring) ∧ (∀ N, ∃ t₀, ∀ t, t₀ ≤ t → StepCompletionInclusions.IsAdicLimitInPow w S1.ambientSubring N (Ψζ t)) ∧
  ValuationHasSum w (fun t => Ψζ t * rc.ζ ^ t) ψ ∧
  (∀ j, j ≤ J → w (psc j * (σ.U - rc.c) ^ j) ≤ w (psc j0 * (σ.U - rc.c) ^ j0)) ∧
  (∀ j, j ≤ J → w (psc j * (σ.U - rc.c) ^ j) = w (psc j0 * (σ.U - rc.c) ^ j0) →
    ∃ t : ℕ, (j : ℤ) = j0 + rc.e * ((t : ℤ) - s)) ∧
  (∀ t : ℕ, w (Ψζ t * rc.ζ ^ t -
      ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + rc.e * ((t : ℤ) - s)),
        psc j * (σ.U - rc.c) ^ j) < w (psc j0 * (σ.U - rc.c) ^ j0)) ∧
  (rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p → HasMonomialFrobeniusExpansion p w S1p Ψζ 0 1 rc.a1 rc.j1)

def ExistsDominantTermLink (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  ∃ S1 Ψζ psc J j0 s, IsDominantTermLink w σ rc S1 Ψζ psc J j0 s

def MonomialCaseLinkedListConditions (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  MonomialCaseListConditions p w σ j a rc ∧ ExistsDominantTermLink w σ rc

def HasReexpansionWithReductionOrder (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc)) (Ψζ : ℕ → Ω) (μ : Ω) : Prop :=
  ∃ (Ψ' : ℕ → Ω) (k : ℕ), (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
    IsStrassmannIndex w Ψ' (w (nextCoord σ.toUniformizationState rc)) k ∧
    ∀ i < k, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * (Ψζ t * rc.ζ ^ t)) b → w b < w μ
end

variable (p : ℕ) [Fact p.Prime]

def MonomialCaseLinkedListRecordExists : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω),
    IsPrepared p w σ.toUniformizationState j a → IsRamifiedCase p w σ → ∃ rc : StepRecord p w σ.toUniformizationState, MonomialCaseLinkedListConditions w σ j a rc

def MonomialCaseSuccessorOfLinkedList : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), IsPrepared p w σ.toUniformizationState j a → IsRamifiedCase p w σ → MonomialCaseLinkedListConditions w σ j a rc →
    ∃ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, IsRamifiedStepFull p w σ σ' rc ∧ σ'.potential * p ≤ σ.potential

def ReexpansionReductionOrderOfLink (b : Bool) : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch → rc.fold = b →
    ∀ S1 Ψζ psc J j0 s, IsDominantTermLink w σ rc S1 Ψζ psc J j0 s → HasReexpansionWithReductionOrder w σ rc ch Ψζ (psc j0 * (σ.U - rc.c) ^ j0)

def ReductionOrderRootCountBound : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → ∀ S1 Ψζ psc J j0 s, IsDominantTermLink w σ rc S1 Ψζ psc J j0 s → ∀ k : ℕ,
    (∀ i < k, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * (Ψζ t * rc.ζ ^ t)) b →
      w b < w (psc j0 * (σ.U - rc.c) ^ j0)) → k * p ≤ rootCountShifted w σ rc psc J

def ReexpansionPotentialMulLe : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → ExistsDominantTermLink w σ rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∃ Ψ' : ℕ → Ω, (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      potential w (nextField σ.toUniformizationState rc : Set Ω) (nextCoord σ.toUniformizationState rc) Ψ' * p ≤ σ.potential

def ReexpansionWithChartInclusions : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → ExistsDominantTermLink w σ rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) ∧
    (∀ i, IsMonomialInCompletion w (nextRing σ.toUniformizationState rc ch) (ch.boundary p w) (rc.Sp.boundary p w i)) ∧
    (rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch)) ∧
    ∃ Ψ' : ℕ → Ω, (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      potential w (nextField σ.toUniformizationState rc : Set Ω) (nextCoord σ.toUniformizationState rc) Ψ' * p ≤ σ.potential

variable {p}

theorem existsRamifiedStepFullOverField_of_linkedListRecord (hD : MonomialCaseLinkedListRecordExists.{u} p) (hN : MonomialCaseSuccessorOfLinkedList.{u} p) : ExistsRamifiedStepFullOverField.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hRamifiedStepFull
  refine (hD Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hRamifiedStepFull).elim fun rc hrc => ?_
  refine (hN Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a rc hP hRamifiedStepFull hrc).elim fun σ' h' => ?_
  exact ⟨σ', rc, h'.1, hrc.1.1.1.2.1, hrc.1.1.1.2.2.1, h'.2⟩

theorem reexpansionPotentialMulLe_of_rootCountLePotential (hO : RootCountLePotential.{u} p) (hf : ReexpansionReductionOrderOfLink.{u} p false) (ht : ReexpansionReductionOrderOfLink.{u} p true)
    (hC : ReductionOrderRootCountBound.{u} p) : ReexpansionPotentialMulLe.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hL hF ch hCh
  obtain ⟨S1, Ψζ, psc, J, j0, s, hL⟩ := hL
  have hold := hO Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy psc J j0 hL.2.1
  have hN : HasReexpansionWithReductionOrder w σ rc ch Ψζ (psc j0 * (σ.U - rc.c) ^ j0) := by
    cases hb : rc.fold
    · exact hf Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hb S1 Ψζ psc J j0 s hL
    · exact ht Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hb S1 Ψζ psc J j0 s hL
  obtain ⟨Ψ', k, hmem, hsumW, hidx, hk0⟩ := hN
  have hk := hC Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy S1 Ψζ psc J j0 s hL k hk0
  refine ⟨Ψ', hmem, hsumW, ?_⟩
  have hU0 : w (nextCoord σ.toUniformizationState rc) ≠ 0 := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  have hpot := DominantIndex.potential_le_of_isStrassmannIndex (l := (nextField σ.toUniformizationState rc : Set Ω)) (zero_mem _) hU0 Ψ' k hidx
  calc potential w (nextField σ.toUniformizationState rc : Set Ω) (nextCoord σ.toUniformizationState rc) Ψ' * (p : ℕ∞)
      ≤ (k : ℕ∞) * (p : ℕ∞) := by gcongr
    _ = ((k * p : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ ((rootCountShifted w σ rc psc J : ℕ) : ℕ∞) := Nat.cast_le.2 hk
    _ ≤ σ.potential := hold

theorem reexpansionWithChartInclusions_of_reexpansionPotentialMulLe (hN : ReexpansionPotentialMulLe.{u} p) : ReexpansionWithChartInclusions.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hL hF ch hCh
  have hh := ChartRingsInCompletion.chartRingsSubsetCompletion_of_coefficientField (HasseTaylorExpansion.chartRingSubsetCompletionOfCoefficientField p) HasseTaylorExpansion.chartRingsSubsetCompletionOfFold Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc
    hHy hF ch hCh
  exact ⟨hh.1, ChartRingsInCompletion.isMonomialInCompletion_refinedChart_boundary σ j a rc hHy.2.2 ch hCh hh.2, hh.2,
    hN Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hL hF ch hCh⟩

theorem monomialCaseSuccessorOfLinkedList_of_reexpansionWithChartInclusions (hF : HasNextFieldInvariantsOfStepHypotheses.{u} p) (hCh : ExistsChart.{u} p) (hX : ReexpansionWithChartInclusions.{u} p) : MonomialCaseSuccessorOfLinkedList.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hP hRamifiedStepFull hC'
  obtain ⟨hC, hLk⟩ := hC'
  have hH : StepHypotheses σ j a rc := ⟨hP, hRamifiedStepFull, hC⟩
  have hGC := nextGround_ringEquiv_isTriviallyValued_isFFinite p Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH
  have hFC := hF Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH
  obtain ⟨ch, hch⟩ := hCh Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH hFC
  obtain ⟨hM1, hMH, hM1f, Ψ', hΨ', hψ', hpot⟩ := hX Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH hLk hFC ch hch
  obtain ⟨ι, ρ', hρ', hι, htr, hff⟩ := exists_ringEquiv_nextGround_close σ j a rc hC hGC
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f10, f11, f12, f13⟩ := hFC
  let s0 : UniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ :=
    { κ := nextGround σ.toUniformizationState rc, ι := ι, ρ := ρ', hρ := hρ', hι := hι, triv := htr, ffin := hff,
      l := nextField σ.toUniformizationState rc, vff := f1, thick := f2, trdeg := f3, inF := f4, rr := f5, dd := f6,
      U := nextCoord σ.toUniformizationState rc, Uin := f7, dense := f8, hU := valuation_nextCoord_lt_one σ j a rc hC, ch := ch, Ψ := Ψ', hΨ := hΨ', hψ := hψ' }
  refine ⟨{ toUniformizationState := s0, thickU := f10, rrU := f11, ddU := f12, Utr := f13 }, ?_, hpot⟩
  obtain ⟨⟨hStepData, hc1, hc2, hmono0, -⟩, hList⟩ := hC
  obtain ⟨k1, hj, ha, hRef, hal, hcl, hdist, hne, he, hζ, hν, hVI, hxn, hxnm, hbd, hUc, hκS, hW, happ, hκ1, htv1,
    hff1, hκa, hκb, hG, hl1, S1, hS1, hring, hrange, hnf, hfd⟩ := hStepData
  refine ⟨k1, hc1, hM1, ?_, ?_, hmono0, hRef, hal, hcl, ⟨hc2, hList.1⟩, hdist, hne, he, hζ, hν, hVI, hxn, hxnm, hbd,
    hUc, hκS, hW, happ, hκ1, htv1, hff1, hκa, hκb, hG, hl1, S1, hS1, hring, hrange, hMH, fun hf => ?_, fun hf => ?_⟩
  · rw [hj]; exact hP.1
  · rw [hj, ha]; exact hP.2.2.1
  · obtain ⟨hc2l, hwζ⟩ := hnf hf
    obtain ⟨hc2ch, hsub, hden, hmb, hmy, hmc2⟩ := hch.1 hf S1 hS1
    have hk := nextGround_eq_of_not_folded σ.toUniformizationState rc hf
    refine ⟨hc2l, hc2ch, hwζ, hk, ?_, hsub, hden, hmb, hmy, hmc2, ?_⟩
    · show ((IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (nextFieldGenerators σ.toUniformizationState rc) : IntermediateField _ Ω) :
        Set Ω) = rc.l1
      rw [hl1, coe_adjoin_eq_closure_union, coe_adjoin_eq_closure_union, hk, nextFieldGenerators, if_neg (by simp [hf])]
    · show nextCoord σ.toUniformizationState rc = _
      rw [nextCoord, if_neg (by simp [hf])]
  · obtain ⟨S1p, hS1p, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, hmul, hs1, r16, r17, r18, -⟩ := hfd hf
    obtain ⟨hsub, hζch, hden, hmb, hmy, hmh⟩ := hch.2 hf S1p hS1p
    have hk := nextGround_eq_fieldRange_of_folded σ.toUniformizationState rc hf S1p hmul hs1
    refine ⟨S1p, hS1p, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, hmul, hs1, r16, r17, r18,
      hM1f hf S1p hS1p, fun x => ?_, ?_, fun hl => ?_, fun hl => ?_, hsub, hζch, hden, hmb, hmy, hmh⟩
    · show x ∈ nextGround σ.toUniformizationState rc ↔ _
      rw [hk, RingHom.mem_fieldRange]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g, g.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
    · show ((IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (nextFieldGenerators σ.toUniformizationState rc) : IntermediateField _ Ω) :
        Set Ω) = _
      rw [coe_adjoin_eq_closure_union, coe_adjoin_eq_closure_union, nextFieldGenerators, if_pos hf, hS1p]
      rfl
    · show nextCoord σ.toUniformizationState rc = _
      rw [nextCoord, if_pos hf, if_neg (by simp [hl])]
    · show nextCoord σ.toUniformizationState rc = _
      rw [nextCoord, if_pos hf, if_pos hl]

theorem existsRamifiedStepFullOverField_of_reexpansionPotentialMulLe (hD : MonomialCaseLinkedListRecordExists.{u} p) (hF : HasNextFieldInvariantsOfStepHypotheses.{u} p) (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hI : TwistInjective.{u} p)
    (hC : ReexpansionPotentialMulLe.{u} p) : ExistsRamifiedStepFullOverField.{u} p :=
  existsRamifiedStepFullOverField_of_linkedListRecord hD (monomialCaseSuccessorOfLinkedList_of_reexpansionWithChartInclusions hF (existsChart_of_existsChartOfFold p hN (existsChartOfFold_of_twistInjective p hN hI)) (reexpansionWithChartInclusions_of_reexpansionPotentialMulLe hC))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
