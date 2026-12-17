import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AbsoluteCoordinatesPIndependence
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldTwistInjectivity
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedFieldConditions
open scoped NNReal IntermediateField
open Polynomial

universe u


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_of_mem_nextField_of_subset (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (T : Subfield Ω)
    (hk : ((nextGround σ rc : Subfield Ω) : Set Ω) ⊆ T) (hg : nextFieldGenerators σ rc ⊆ T) : ∀ x ∈ nextField σ rc, x ∈ T := by
  intro x hx
  have hx' : x ∈ ((nextField σ rc : IntermediateField (nextGround σ rc) Ω) : Set Ω) := hx
  rw [nextField, coe_adjoin_eq_closure_union] at hx'
  exact (Subfield.closure_le.2 (Set.union_subset hk hg)) hx'

theorem mem_valuationClosure_nextField_nextCoord_of_folded (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = true)
    (hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G) (hU : σ.U ∈ valuationClosure w G) :
    (∀ x ∈ nextField σ.toUniformizationState rc, x ∈ valuationClosure w G) ∧ nextCoord σ.toUniformizationState rc ∈ valuationClosure w G ∧ ∀ x ∈ rc.l1, x ∈ valuationClosure w G := by
  obtain ⟨-, -, -, -, -, hc, -, -, -, -, ⟨ν, hζ⟩, -, -, hxn, -, -, hκS, -, -, hκ1S, -, -, -, -, -, hl1, S1, -, -, -,
    -, hfd⟩ := hC
  obtain ⟨S1p, hS1p, -, -, -, -, ha1S, -, -, hw1, hHa, hh1eq, -, hh1, hsigS, hmul, hs1, hSa, hδ, hprod, -⟩ := hfd hf
  have hSpr : ((rc.Sp.ambientSubring : Subring Ω) : Set Ω) ⊆ valuationClosure w G := fun g hg => hl g (ExchangeFieldConditions.mem_of_mem_ambientSubring rc.Sp hg)
  have hhat := ExchangeFieldConditions.adicCompletion_subset_valuationClosure G _ hSpr
  have hSp : ∀ g ∈ rc.Sp.ambientSubring, g ∈ valuationClosure w G := fun g hg => hSpr hg
  have hbd : ∀ i, rc.Sp.boundary p w i ∈ valuationClosure w G := fun i => hSp _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i)
  have hUc : σ.U - rc.c ∈ valuationClosure w G := sub_mem hU (hl _ hc)
  have hx : ∀ k, rc.xn k ∈ valuationClosure w G := by
    intro k
    obtain ⟨e, b, hk⟩ := hxn k
    rw [hk]
    exact mul_mem (prod_mem fun i _ => zpow_mem (hbd i) _) (zpow_mem hUc _)
  have hy : ∀ i, ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ valuationClosure w G := fun i => hSp _ (Subalgebra.mem_map.2 ⟨_, (rc.Sp.y i).2, rfl⟩)
  have hS : ∀ x ∈ rc.κS, x ∈ valuationClosure w G := fun x hx => hhat (hκS x hx)
  have hζT : rc.ζ ∈ valuationClosure w G := by
    rw [hζ]
    exact div_mem (pow_mem hUc _) (prod_mem fun i _ => zpow_mem (hbd i) _)
  have hl1T : ∀ x ∈ rc.l1, x ∈ valuationClosure w G := by
    intro x hx0
    have h1 : x ∈ (rc.l1 : Set Ω) := hx0
    rw [hl1, coe_adjoin_eq_closure_union] at h1
    refine (Subfield.closure_le.2 (Set.union_subset (fun y hy => hS y (hκ1S hy)) ?_)) h1
    rintro y ((hy | ⟨k, rfl⟩) | ⟨i, rfl⟩)
    · exact hS y hy
    · exact hx k
    · exact hy i
  have hS1r : ((S1p.ambientSubring : Subring Ω) : Set Ω) ⊆ valuationClosure w G := fun g hg => hl1T g (ExchangeFieldConditions.mem_of_mem_ambientSubring S1p hg)
  have hS1h := ExchangeFieldConditions.adicCompletion_subset_valuationClosure G _ hS1r
  have hDin : ∀ i, rc.DD1 i rc.a1 ∈ adicCompletion w S1p.ambientSubring := fun i => hHa.2.2.1 i _ (ExchangeNextChart.mem_adicCompletion_of_mem _ ha1S)
  have hDle : ∀ i, w (rc.DD1 i rc.a1) ≤ 1 :=
    fun i => ExchangeFieldConditions.valuation_le_one_of_mem_adicCompletion _ (fun x hx => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p hx) (hDin i)
  have hT : rc.ζ ^ p ^ rc.j1 ∈ valuationClosure w G := pow_mem hζT _
  have hH0 : 0 < w rc.h1 := by rw [hh1]; exact one_pos
  have hH1 : w rc.h1 ≤ 1 := le_of_eq hh1
  have hD0 : rc.DD1 0 rc.a1 = rc.a1 := hHa.1 _ (ExchangeNextChart.mem_adicCompletion_of_mem _ ha1S)
  have hsmall : w (rc.DD1 0 rc.a1 - rc.ζ ^ p ^ rc.j1) = w rc.δ1 * w rc.h1 := by
    rw [hD0, ← Valuation.map_neg, neg_sub, hprod]
  have hlt : w rc.δ1 < w rc.h1 := by rw [hh1]; exact hδ
  have hsm2 : w rc.δ1 * w rc.h1 < w rc.h1 ^ 2 := by
    rw [_root_.sq]; exact mul_lt_mul_of_pos_right hlt hH0
  obtain ⟨δ, hδH, hδS, -⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.newtonUniqueRootOnDisc (valuationClosure w G) (w.comap (valuationClosure w G).subtype)
    (ExchangeFieldConditions.isCompleteValuation_valuationClosure hΩ G) (fun i => ⟨_, hS1h (hDin i)⟩) ⟨_, hT⟩ (w rc.h1) hH0 hH1
    (by rw [Valuation.comap_apply]; show w (rc.DD1 1 _) = _; rw [← hh1eq])
    (fun i _ => by rw [Valuation.comap_apply]; exact hDle i)
    (by rw [Valuation.comap_apply]; show w (rc.DD1 0 _ - _) < _; rw [hsmall]; exact hsm2)
  have hδH' : w (δ : Ω) * w rc.h1 = w rc.δ1 * w rc.h1 := by
    rw [Valuation.comap_apply] at hδH
    rw [← hsmall]
    exact hδH
  have hδv : w (δ : Ω) = w rc.δ1 := mul_right_cancel₀ hH0.ne' hδH'
  obtain ⟨_, -, -, huniq⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.newtonUniqueRootOnDisc Ω w hΩ
    (fun i => rc.DD1 i rc.a1) (rc.ζ ^ p ^ rc.j1) (w rc.h1)
    hH0 hH1 (by rw [← hh1eq]) (fun i _ => hDle i) (by rw [hsmall]; exact hsm2)
  have e1 := huniq rc.δ1 hlt hSa
  have e2 := huniq (δ : Ω) (hδv ▸ hlt) (by
    have := ExchangeFieldConditions.valuationHasSum_coe (valuationClosure w G) _ _ hδS
    simpa using this)
  have hδT : rc.δ1 ∈ valuationClosure w G := by rw [e1, ← e2]; exact δ.2
  have hsig : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ valuationClosure w G := fun g hg =>
    ExchangeFieldConditions.mem_valuationClosure_of_valuationHasSum G (fun i => mul_mem (hS1h (hHa.2.2.1 i _ (ExchangeNextChart.mem_adicCompletion_of_mem _ hg))) (pow_mem hδT i))
      (hsigS g hg)
  have hkap : ((nextGround σ.toUniformizationState rc : Subfield Ω) : Set Ω) ⊆ valuationClosure w G := by
    intro x hx
    have hx' : x ∈ nextGround σ.toUniformizationState rc := hx
    rw [nextGround, if_pos hf] at hx'
    refine (Subfield.closure_le (t := valuationClosure w G)).2 ?_ hx'
    rintro _ ⟨g, hg, rfl⟩
    exact hsig g (ground_mem_ambientSubring S1p ⟨g, hg⟩)
  have hl33 := mem_of_mem_nextField_of_subset σ.toUniformizationState rc (valuationClosure w G) hkap (by
    rw [nextFieldGenerators, if_pos hf]
    rintro x (⟨g, hg, rfl⟩ | hx)
    · rw [hS1p] at hg
      exact hsig g hg
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hζT)
  refine ⟨hl33, ?_, hl1T⟩
  have h1 := hsig _ hw1
  have h2 : rc.w1 ∈ valuationClosure w G := hS1r hw1
  unfold nextCoord
  rw [if_pos hf]
  split_ifs
  · exact sub_mem (div_mem h2 h1) (one_mem _)
  · exact sub_mem h2 h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem foldSubstitution_mem_nextField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = true)
    (S1p : CoordinateChart p w rc.κ1 rc.l1) (hS1p : rc.S1p = some S1p) {g : Ω} (hg : g ∈ S1p.ambientSubring) :
    rc.sig1 g ∈ nextField σ rc := by
  apply IntermediateField.subset_adjoin
  rw [nextFieldGenerators, if_pos hf]
  refine Or.inl ⟨g, ?_, rfl⟩
  rw [hS1p]
  exact hg

theorem rationalRank_nextField_of_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = true)
    (hd : ThickLocalUniformization.InValuationClosure w ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω)
      ((σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) : Set Ω))
    (hd1 : ThickLocalUniformization.InValuationClosure w ((rc.l1 : IntermediateField rc.κ1 Ω) : Set Ω)
      ((σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) : Set Ω)) :
    Desingularization.rationalRank (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = r₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hxI, -, -, -, -, -, -, -, -, -, -, -, -, -, hl1, S1, -, -, -, -, hfd⟩ := hC
  obtain ⟨S1p, hS1p, -, -, -, -, -, -, -, hw1, hHa, -, -, -, hsigS, -, -, -, hδ, -, -⟩ := hfd hf
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hvM : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w M) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hbM := ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card σ.κ M hvM
  have hsub : {m | ∃ x : Fin m → nextField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x} ⊆
      {m | ∃ x : Fin m → M, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w M) x} := by
    rintro m ⟨x, hx⟩
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hd x hx
  have hsub1 : {m | ∃ x : Fin m → rc.l1, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w rc.l1) x} ⊆
      {m | ∃ x : Fin m → M, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w M) x} := by
    rintro m ⟨x, hx⟩
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hd1 x hx
  have hxl1 : ∀ k, rc.xn k ∈ rc.l1 := fun k => by
    have : rc.xn k ∈ (rc.l1 : Set Ω) := by
      rw [hl1]; exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨k, rfl⟩))
    exact this
  have hmem1 : Desingularization.rationalRank (Desingularization.restrict w σ.l) ∈ {m | ∃ x : Fin m → rc.l1, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w rc.l1) x} := by
    refine ⟨fun i => ⟨rc.xn i, hxl1 i⟩, ?_⟩
    rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff (w := w)]
    exact hxI
  have hr1 : Desingularization.rationalRank (Desingularization.restrict w σ.l) ≤ Desingularization.rationalRank (Desingularization.restrict w rc.l1) := le_csSup (hbM.mono hsub1) hmem1
  have hval : ∀ i, w (rc.sig1 (S1p.boundary p w i)) = w (S1p.boundary p w i) := by
    intro i
    have hbS := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring S1p i
    by_cases h : S1p.boundary p w i = rc.w1
    · have hl : rc.w1log = true := by
        rcases hHa.2.2.2.1 with ⟨hl, _⟩ | ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
        · exact hl
        · exact absurd (h.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_param S1p i k)
        · exact absurd (h.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_residueCoord S1p i k)
      have hs := ExchangeNextChart.eq_sum_range_of_valuationHasSum 2 (fun k hk => by rw [hHa.2.2.2.2.2.2 k hk, zero_mul]) (hsigS _ hw1)
      rw [h, hs, Finset.sum_range_succ, Finset.sum_range_one, hHa.1 _ (ExchangeNextChart.mem_adicCompletion_of_mem _ hw1),
        hHa.2.2.2.2.2.1, hl]
      simp only [ite_true, pow_zero, pow_one, mul_one]
      have h1 : w (1 + rc.δ1) = 1 := by
        rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
      rw [show rc.w1 + rc.w1 * rc.δ1 = rc.w1 * (1 + rc.δ1) by ring, map_mul, h1, mul_one]
    · have hs := ExchangeNextChart.eq_sum_range_of_valuationHasSum 1 (fun k hk => by
        rw [hHa.2.2.2.2.1 k hk _ h (Or.inl ⟨i, rfl⟩), zero_mul]) (hsigS _ hbS)
      rw [hs, Finset.sum_range_one, pow_zero, mul_one, hHa.1 _ (ExchangeNextChart.mem_adicCompletion_of_mem _ hbS)]
  have hch := S1p.chart.2.1
  have hmem : Desingularization.rationalRank (Desingularization.restrict w rc.l1) ∈
      {m | ∃ x : Fin m → nextField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x} := by
    refine ⟨fun i => ⟨rc.sig1 (S1p.boundary p w i),
      foldSubstitution_mem_nextField σ.toUniformizationState rc hf S1p hS1p (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring S1p i)⟩, ?_, ?_⟩
    · intro i h0
      have h1 := hch.1 i
      apply h1
      have : w (S1p.boundary p w i) = 0 := by
        rw [← hval i]
        have := congrArg (fun z : nextField σ.toUniformizationState rc => w (z : Ω)) h0
        simpa using this
      have h2 : S1p.boundary p w i = 0 := (map_eq_zero w).1 this
      exact Subtype.ext h2
    · intro e he
      apply hch.2 e
      have : ∀ i, Desingularization.restrict w rc.l1 ((S1p.x i : S1p.S) : rc.l1) =
          Desingularization.restrict w (nextField σ.toUniformizationState rc) ⟨rc.sig1 (S1p.boundary p w i),
            foldSubstitution_mem_nextField σ.toUniformizationState rc hf S1p hS1p (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring S1p i)⟩ :=
        fun i => (hval i).symm
      simpa only [this] using he
  have hr2 : Desingularization.rationalRank (Desingularization.restrict w rc.l1) ≤ Desingularization.rationalRank (Desingularization.restrict w (nextField σ.toUniformizationState rc)) := le_csSup (hbM.mono hsub) hmem
  have hrr := σ.rr
  have hrrU := σ.rrU
  have hup : Desingularization.rationalRank (Desingularization.restrict w (nextField σ.toUniformizationState rc)) ≤ r₀ := by
    unfold Desingularization.rationalRank at hrrU ⊢
    exact csSup_le ⟨_, hmem⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hrrU
  omega

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem residueTrdeg_nextField_eq_of_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = true)
    (hd : ThickLocalUniformization.InValuationClosure w ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω)
      ((σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) : Set Ω))
    (e : σ.κ ≃+* nextGround σ.toUniformizationState rc) (hclose : ∀ g : σ.κ, w ((g : Ω) - (e g : nextGround σ.toUniformizationState rc)) < 1)
    (hj2 : ∀ c : nextGround σ.toUniformizationState rc, w ((c : Ω) - (e.symm c : Ω)) < 1)
    (hkap1 : ∀ c : nextGround σ.toUniformizationState rc, w (c : Ω) ≤ 1) (hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1) :
    Desingularization.residueTrdeg (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = d₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hres, -, -, -, -, -, -, -, S1, hS1, hring, -, -,
    hfd⟩ := hC
  obtain ⟨S1p, hS1p, hRef, -, -, -, -, -, -, -, hHa, -, -, -, hsigS, -, -, -, hδ, -, -⟩ := hfd hf
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hvM : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w M) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hbM := ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ M hvM
  have hsub := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (K₂ := M) (e : σ.κ →+* nextGround σ.toUniformizationState rc)
    (fun g => by rw [RingHom.coe_coe]; exact hclose g) hkap1 hd
  have hκS1 : ∀ x ∈ rc.κS, x ∈ S1p.ambientSubring := by
    intro x hx
    apply mem_ambientSubring_of_refinesMonomially hRef
    refine (hring x).2 ⟨x, Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : rc.κS), 1, one_mem _, map_one w, (div_one x).symm⟩
  obtain ⟨W, hW⟩ := rc.Sp.chart.2.2
  have hz : ∀ i, ∃ g ∈ rc.κS, w ((((W i : rc.Sp.S) : σ.l) : Ω) - g) < 1 := fun i =>
    hres _ (ExchangeNextChart.mem_adicCompletion_of_mem _ (Subalgebra.mem_map.2 ⟨_, (W i).2, rfl⟩))
  choose z hzS hzl using hz
  have hzl' : ∀ i, w ((((W i : rc.Sp.S) : σ.l) : Ω) - rc.sig1 (z i)) < 1 := by
    intro i
    refine lt_of_le_of_lt (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.valuation_sub_le_max_sub (w := w) _ (z i) _) (max_lt (hzl i) ?_)
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (valuation_sub_le_of_isHasseDerivationAlong S1p hHa rc.sig1 hδ hsigS (hκS1 _ (hzS i))) hδ
  have hmem : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) ∈
      {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
        Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W} :=
    ⟨_, ExchangeFieldConditions.algebraicIndependentResidues_of_close (K₁ := σ.l) (e.symm : nextGround σ.toUniformizationState rc →+* σ.κ)
      (fun c => by rw [RingHom.coe_coe]; exact hj2 c) hκ1 _ hW (fun i => rc.sig1 (z i))
      (fun i => foldSubstitution_mem_nextField σ.toUniformizationState rc hf S1p hS1p (hκS1 _ (hzS i))) hzl'⟩
  have hdd0 := σ.dd
  have hddU := σ.ddU
  have hmem' : d₀ ∈ {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
      Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W} :=
    (congrArg (fun n => n ∈ {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
      Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W}) hdd0).mp hmem
  unfold Desingularization.residueTrdeg at hddU ⊢
  exact le_antisymm (csSup_le ⟨_, hmem'⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hddU)
    (le_csSup (hbM.mono hsub) hmem')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem essFiniteType_nextField_of_folded (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = true)
    (S1p : CoordinateChart p w rc.κ1 rc.l1) (hS1p : rc.S1p = some S1p)
    (hmul : ∀ f ∈ S1p.ambientSubring, ∀ g ∈ S1p.ambientSubring,
      rc.sig1 (f * g) = rc.sig1 f * rc.sig1 g ∧ rc.sig1 (f + g) = rc.sig1 f + rc.sig1 g)
    (hs1 : rc.sig1 1 = 1) : Algebra.EssFiniteType (nextGround σ rc) (nextField σ rc) := by
  classical
  obtain ⟨t, ht⟩ := S1p.fg
  set s : Finset Ω := (t.image (fun b : rc.l1 => rc.sig1 (b : Ω))) ∪ {rc.ζ} with hs
  set A : IntermediateField (nextGround σ rc) Ω := IntermediateField.adjoin (nextGround σ rc) (s : Set Ω) with hA
  have hring_of_S : ∀ f : rc.l1, f ∈ S1p.S → (f : Ω) ∈ S1p.ambientSubring := fun f hf =>
    Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
  have hBS : ∀ b : rc.l1, b ∈ S1p.B → b ∈ S1p.S := fun b hb =>
    (S1p.loc b).2 ⟨b, hb, 1, one_mem _, map_one _, (div_one b).symm⟩
  have hkA : ∀ c ∈ rc.κ1, rc.sig1 c ∈ A := fun c hc => by
    have : rc.sig1 c ∈ nextGround σ rc := by
      rw [nextGround, if_pos hf]; exact Subfield.subset_closure ⟨c, hc, rfl⟩
    exact A.algebraMap_mem ⟨_, this⟩
  have hB : ∀ b : rc.l1, b ∈ S1p.B → rc.sig1 (b : Ω) ∈ A := by
    intro b hb
    rw [← ht] at hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      apply IntermediateField.subset_adjoin
      rw [hs, Finset.coe_union, Finset.coe_image]
      exact Or.inl ⟨x, hx, rfl⟩
    | algebraMap r => exact hkA r r.2
    | add x y hx hy ihx ihy =>
      have hx' := hring_of_S x (hBS x (by rw [← ht]; exact hx))
      have hy' := hring_of_S y (hBS y (by rw [← ht]; exact hy))
      show rc.sig1 ((x : Ω) + (y : Ω)) ∈ A
      rw [(hmul _ hx' _ hy').2]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have hx' := hring_of_S x (hBS x (by rw [← ht]; exact hx))
      have hy' := hring_of_S y (hBS y (by rw [← ht]; exact hy))
      show rc.sig1 ((x : Ω) * (y : Ω)) ∈ A
      rw [(hmul _ hx' _ hy').1]
      exact mul_mem ihx ihy
  have hR : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ A := by
    intro g hg
    obtain ⟨f, hfS, rfl⟩ := (show g ∈ S1p.S.map rc.l1.val from hg)
    show rc.sig1 (f : Ω) ∈ A
    obtain ⟨g', hg', h, hh, hw, hfe⟩ := (S1p.loc f).1 hfS
    have hw' : w (h : Ω) = 1 := hw
    have hh0 : (h : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hw'; exact zero_ne_one hw'
    have hh0' : h ≠ 0 := fun h0 => hh0 (by rw [h0]; rfl)
    have hg'R := hring_of_S g' (hBS g' hg')
    have hhR := hring_of_S h (hBS h hh)
    have hinvS : h⁻¹ ∈ S1p.S := (S1p.loc h⁻¹).2 ⟨1, one_mem _, h, hh, hw, by rw [one_div]⟩
    have hinvR := hring_of_S _ hinvS
    have hfR := hring_of_S f hfS
    have e1 : (f : Ω) * h = g' := by
      rw [hfe]
      show ((g' : Ω) / (h : Ω)) * h = g'
      field_simp
    have e2 : (h : Ω) * ((h⁻¹ : rc.l1) : Ω) = 1 := by
      show (h : Ω) * (h : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ hh0
    have hσh : rc.sig1 h * rc.sig1 ((h⁻¹ : rc.l1) : Ω) = 1 := by rw [← (hmul _ hhR _ hinvR).1, e2, hs1]
    have hσh0 : rc.sig1 h ≠ 0 := left_ne_zero_of_mul_eq_one hσh
    have e3 : rc.sig1 f * rc.sig1 h = rc.sig1 g' := by rw [← (hmul _ hfR _ hhR).1, e1]
    have : rc.sig1 f = rc.sig1 g' / rc.sig1 h := by rw [← e3]; field_simp
    rw [this]
    exact div_mem (hB g' hg') (hB h hh)
  refine IntermediateField.essFiniteType_iff.2 ⟨s, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [hs, Finset.coe_union, Finset.coe_image, Finset.coe_singleton] at hx
    rcases hx with ⟨b, hbt, rfl⟩ | hx
    · exact foldSubstitution_mem_nextField σ rc hf S1p hS1p (hring_of_S b (hBS b (by rw [← ht]; exact Algebra.subset_adjoin hbt)))
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      apply IntermediateField.subset_adjoin
      rw [nextFieldGenerators, if_pos hf]
      exact Or.inr rfl
  · show IntermediateField.adjoin (nextGround σ rc) (nextFieldGenerators σ rc) ≤ A
    rw [IntermediateField.adjoin_le_iff, nextFieldGenerators, if_pos hf]
    rintro x (⟨g, hg, rfl⟩ | hx)
    · rw [hS1p] at hg
      exact hR g hg
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      apply IntermediateField.subset_adjoin
      rw [hs, Finset.coe_union, Finset.coe_singleton]
      exact Or.inr rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable abbrev adjoinParameterField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : IntermediateField (nextGround σ rc) Ω :=
  nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯

theorem rationalRank_pos_of_isRankOneFunctionFieldValuation {κ : Subfield Ω} (L : IntermediateField κ Ω) (hv : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    0 < Desingularization.rationalRank (Desingularization.restrict w L) := by
  obtain ⟨x, hx0, hx1⟩ := hv.2.2
  have hmem : 1 ∈ {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x} := by
    refine ⟨fun _ => x, fun _ h => hx0 (by rw [show x = 0 from h, map_zero]), fun a ha => ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    rw [Fin.prod_univ_one] at ha
    show a 0 = 0
    exact (zpow_eq_one_iff_right₀ (by positivity) hx1).1 ha
  unfold Desingularization.rationalRank
  exact lt_of_lt_of_le one_pos (le_csSup (ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card κ L hv) hmem)

theorem exists_valuation_ne_zero_ne_one_of_rationalRank_pos {k : Subfield Ω} (K : IntermediateField k Ω) (h : 0 < Desingularization.rationalRank (Desingularization.restrict w K)) :
    ∃ x : K, Desingularization.restrict w K x ≠ 0 ∧ Desingularization.restrict w K x ≠ 1 := by
  unfold Desingularization.rationalRank at h
  have hne : ({m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} : Set ℕ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty] at h
    exact absurd h (not_lt_bot)
  have hbdd : BddAbove ({m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} : Set ℕ) := by
    by_contra hb
    rw [Nat.sSup_of_not_bddAbove hb] at h
    exact lt_irrefl _ h
  obtain ⟨x, hx⟩ := Nat.sSup_mem hne hbdd
  refine ⟨x ⟨0, h⟩, (Valuation.ne_zero_iff _).2 (hx.1 _), fun h1 => ?_⟩
  have h2 := hx.2 (Pi.single ⟨0, h⟩ 1) (by
    rw [Finset.prod_eq_single ⟨0, h⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero]) (by simp)]
    rw [Pi.single_eq_same, zpow_one, h1])
  have h3 := congrFun h2 ⟨0, h⟩
  simp at h3

theorem trdeg_nextField_add_one_of_hasPDegree (hΩ : ThickLocalUniformization.IsCompleteValuation w) (K0 : Subfield Ω) (hK0 : (K0 : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (φ : σ.κ ≃+* nextGround σ.toUniformizationState rc)
    (hvff : Desingularization.IsRankOneFunctionFieldValuation (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)))
    {n m : ℕ} (hn : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) n) (hm : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc).toSubfield m)
    (hmn : m + 1 = n) :
    Algebra.trdeg (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) + 1 = (n₀ : Cardinal) := by
  classical
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hFp : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) (e + d + 1) := by
    set F := valuationClosure w K0
    have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
      (mem_valuationClosure w).2 fun ε hε => by
        obtain ⟨c, hc, h⟩ := hx ε hε
        exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
    have hlF : σ.l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
    have hUF : σ.U ∈ F := hmemF _ σ.Uin
    set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
    let FI : IntermediateField σ.κ Ω := F.toIntermediateField fun x => hlF (σ.l.algebraMap_mem x)
    have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
    have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
      intro x hx ε hε
      obtain ⟨c, hc, h1⟩ := (mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
      have hc' : c ∈ K₀ := by rw [← hK0]; exact hc
      obtain ⟨g, hg, h2⟩ := σ.dense c hc' (ε / 2) (half_pos hε)
      refine ⟨g, hg, ?_⟩
      rw [show x - g = (x - c) + (c - g) by ring]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
    have hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
    have hKd : Algebra.trdeg σ.κ K = (d + 1 : ℕ) := by
      rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental σ.Utr, hd]; norm_cast
    have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ K e (d + 1) he hKd
    obtain ⟨m', hm'le, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hΩ K.toSubfield F (fun x hx => hKF hx)
      (isClosedForValuation_valuationClosure w K0) (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
    have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
      σ.thickU hKp hm'
    have hm : m' = e + d + 1 := by omega
    rw [← hm]; exact hm'
  have : Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) := hvff.1
  have : CharP (nextGround σ.toUniformizationState rc) p :=
    (nextGround σ.toUniformizationState rc).subtype.charP (nextGround σ.toUniformizationState rc).subtype.injective p
  have : CharP (nextField σ.toUniformizationState rc) p :=
    (algebraMap (nextField σ.toUniformizationState rc) Ω).charP (algebraMap (nextField σ.toUniformizationState rc) Ω).injective p
  have : CharP (valuationClosure w K0) p := (valuationClosure w K0).subtype.charP (valuationClosure w K0).subtype.injective p
  have hke : PBasisAndFrobeniusFiniteness.HasPDegree p (nextGround σ.toUniformizationState rc) e := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (nextField σ.toUniformizationState rc)
  have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc) (e + d') :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
  have hnn := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (valuationClosure w K0)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ hn)).2 _ _ hn hFp
  have hm2 : m = e + d := by omega
  have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc) (e + d) := hm2 ▸ hm
  have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (nextField σ.toUniformizationState rc)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
  have hdd : d' = d := by omega
  rw [hd', hdd]
  have htr := σ.trdeg
  rw [hd] at htr
  exact htr


variable (p) in
def FoldClosureAndPDegreeDrop (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  (∀ x ∈ σ.l, x ∈ valuationClosure w (adjoinParameterField σ.toUniformizationState rc).toSubfield) ∧ σ.U ∈ valuationClosure w (adjoinParameterField σ.toUniformizationState rc).toSubfield ∧
  (∀ F : Subfield Ω, (F : Set Ω) = K₀ → ∃ n m : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) n ∧
    PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc).toSubfield m ∧ m + 1 ≤ n)

theorem nextFieldConditions_of_folded (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hH : StepHypotheses σ j a rc)
    (hf : rc.fold = true) (hR : FoldClosureAndPDegreeDrop p σ rc) : HasNextFieldInvariants σ.toUniformizationState rc := by
  obtain ⟨hT, hUL, hPDegreeDrops⟩ := hR
  have hC : RamifiedStepData p w σ j a rc := hH.2.2.1.1
  have hess : Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -, hfd⟩ := hC
    obtain ⟨S1p, hS1p, -, -, -, -, -, -, -, -, -, -, -, -, -, hmul, hs1, -⟩ := hfd hf
    exact essFiniteType_nextField_of_folded σ.toUniformizationState rc hf S1p hS1p hmul hs1
  obtain ⟨ι, ρ', hρ', hι, htv, -⟩ := exists_ringEquiv_nextGround_close σ j a rc hH.2.2 (nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2)
  obtain ⟨F, hF⟩ := hK
  subst hF
  have hlF0 : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hUF0 : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  obtain ⟨hl33, hU33, hl1F⟩ := mem_valuationClosure_nextField_nextCoord_of_folded hΩ F σ j a rc hC hf hlF0 hUF0
  set L : IntermediateField (nextGround σ.toUniformizationState rc) Ω := adjoinParameterField σ.toUniformizationState rc with hLdef
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hkapF : ∀ x : nextGround σ.toUniformizationState rc, algebraMap (nextGround σ.toUniformizationState rc) Ω x ∈ valuationClosure w F := fun x =>
    hl33 _ (IntermediateField.algebraMap_mem _ x)
  have hLF : ∀ x ∈ L, x ∈ valuationClosure w F := by
    have : L ≤ (valuationClosure w F).toIntermediateField hkapF :=
      sup_le (fun x hx => hl33 x hx) (IntermediateField.adjoin_simple_le_iff.2 hU33)
    exact fun x hx => this hx
  have hκL : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w L.toSubfield := fun x =>
    hT _ (IntermediateField.algebraMap_mem σ.l x)
  have hML : ∀ x ∈ M, x ∈ valuationClosure w L.toSubfield := by
    have : M ≤ (valuationClosure w L.toSubfield).toIntermediateField hκL :=
      sup_le (fun x hx => hT x hx) (IntermediateField.adjoin_simple_le_iff.2 hUL)
    exact fun x hx => this hx
  have hMemValuationClosure : ∀ x ∈ F, x ∈ valuationClosure w M.toSubfield := fun x hx => (mem_valuationClosure w).2 (σ.dense x hx)
  have hFL : ∀ x ∈ F, x ∈ valuationClosure w L.toSubfield := fun x hx =>
    ExchangeFieldConditions.mem_valuationClosure_trans M.toSubfield L.toSubfield hML x (hMemValuationClosure x hx)
  have hD : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (L : Set Ω) := fun x hx => (mem_valuationClosure w).1 (hFL x hx)
  have h12 : ThickLocalUniformization.InValuationClosure w (L : Set Ω) (M : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hLF x hx))
  have h21 : ThickLocalUniformization.InValuationClosure w (M : Set Ω) (L : Set Ω) := fun x hx => (mem_valuationClosure w).1 (hML x hx)
  have hd : ThickLocalUniformization.InValuationClosure w ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω) (M : Set Ω) := fun x hx =>
    h12 x ((le_sup_left : nextField σ.toUniformizationState rc ≤ L) hx)
  have hd1 : ThickLocalUniformization.InValuationClosure w ((rc.l1 : IntermediateField rc.κ1 Ω) : Set Ω) (M : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hl1F x hx))
  obtain ⟨n, m, hn, hm, hmn⟩ := hPDegreeDrops F rfl
  set C : Subfield Ω := Subfield.closure (((nextField σ.toUniformizationState rc).toSubfield : Set Ω) ∪ {nextCoord σ.toUniformizationState rc})
    with hCdef
  have hkC : ∀ x : nextGround σ.toUniformizationState rc, algebraMap (nextGround σ.toUniformizationState rc) Ω x ∈ C := fun x =>
    Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
  have hLC : L ≤ C.toIntermediateField hkC :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hCL : C = L.toSubfield := by
    refine le_antisymm ?_ (fun x hx => hLC hx)
    rw [hCdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact (le_sup_left : nextField σ.toUniformizationState rc ≤ L) hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (le_sup_right : (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ L)
        (IntermediateField.mem_adjoin_simple_self _ _)
  have hFC : ∀ x ∈ F, x ∈ valuationClosure w C := fun x hx => by rw [hCL]; exact hFL x hx
  have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F C hFC x hx)
  have hlF : (nextField σ.toUniformizationState rc).toSubfield ≤ valuationClosure w F := fun x hx => hl33 x hx
  have hb := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ (nextField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU33 (isClosedForValuation_valuationClosure w F) hdense hn hm hmn
  have hc := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hΩ (nextField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU33 (isClosedForValuation_valuationClosure w F) hdense hn hm hb.1
  rw [← hCdef, hCL] at hc
  have htrans : Transcendental (nextField σ.toUniformizationState rc) (nextCoord σ.toUniformizationState rc) := by
    rintro ⟨q, hq0, hqU⟩
    apply hb.2 (q.map (algebraMap (nextField σ.toUniformizationState rc) Ω))
    · exact (Polynomial.map_ne_zero_iff (algebraMap (nextField σ.toUniformizationState rc) Ω).injective).2 hq0
    · intro i ε hε
      refine ⟨((q.coeff i : nextField σ.toUniformizationState rc) : Ω), (q.coeff i).2, ?_⟩
      rw [Polynomial.coeff_map]
      simpa using hε
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hqU
  let e : σ.κ ≃+* nextGround σ.toUniformizationState rc := σ.ι.symm.trans ι
  have hclose : ∀ g : σ.κ, w ((g : Ω) - (e g : nextGround σ.toUniformizationState rc)) < 1 := by
    intro g
    have h1 : w (((ι (σ.ι.symm g) : nextGround σ.toUniformizationState rc) : Ω) - ((σ.ι.symm g : κ₀) : Ω)) ≤ ρ' := hι _
    have h2 : w (((σ.ι (σ.ι.symm g) : σ.κ) : Ω) - ((σ.ι.symm g : κ₀) : Ω)) ≤ σ.ρ := σ.hι _
    rw [RingEquiv.apply_symm_apply] at h2
    show w ((g : Ω) - ((ι (σ.ι.symm g) : nextGround σ.toUniformizationState rc) : Ω)) < 1
    refine lt_of_le_of_lt (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.valuation_sub_le_max_sub (w := w) _ ((σ.ι.symm g : κ₀) : Ω) _) (max_lt (lt_of_le_of_lt h2 σ.hρ) ?_)
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt h1 hρ'
  have hkap1 : ∀ c : nextGround σ.toUniformizationState rc, w (c : Ω) ≤ 1 := by
    intro c
    by_cases h0 : (c : Ω) = 0
    · rw [h0, map_zero]; exact zero_le
    · exact (htv c h0).le
  have hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (σ.triv c hc).le
  have hj2 : ∀ c : nextGround σ.toUniformizationState rc, w ((c : Ω) - (e.symm c : Ω)) < 1 := by
    intro c
    have hc : (c : Ω) = (e (e.symm c) : nextGround σ.toUniformizationState rc) := by rw [RingEquiv.apply_symm_apply]
    rw [hc, ← Valuation.map_sub_swap]
    exact hclose _
  have hrr : Desingularization.rationalRank (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = r₀ := rationalRank_nextField_of_folded σ j a rc hC hf hd hd1
  have hdd : Desingularization.residueTrdeg (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = d₀ :=
    residueTrdeg_nextField_eq_of_folded σ j a rc hC hf hd e hclose hj2 hkap1 hκ1
  have hrrU : Desingularization.rationalRank (Desingularization.restrict w L) = r₀ := (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.rationalRank_eq_of_inValuationClosure w h12 h21).trans σ.rrU
  have hddU : Desingularization.residueTrdeg (nextGround σ.toUniformizationState rc) (Desingularization.restrict w L) = d₀ := by
    have s1 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e : σ.κ →+* nextGround σ.toUniformizationState rc)
      (fun g => by rw [RingHom.coe_coe]; exact hclose g) hkap1 h12
    have s2 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e.symm : nextGround σ.toUniformizationState rc →+* σ.κ)
      (fun c => by rw [RingHom.coe_coe]; exact hj2 c) hκ1 h21
    have hdd := σ.ddU
    unfold Desingularization.residueTrdeg at hdd ⊢
    rw [Set.Subset.antisymm s1 s2]
    exact hdd
  have hvff : Desingularization.IsRankOneFunctionFieldValuation (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) := by
    refine ⟨hess, fun c hc => ?_, ?_⟩
    · show w (c : Ω) = 1
      exact htv c (fun h => hc (Subtype.ext h))
    · refine exists_valuation_ne_zero_ne_one_of_rationalRank_pos _ ?_
      rw [hrr, ← σ.rr]
      exact rationalRank_pos_of_isRankOneFunctionFieldValuation σ.l σ.vff
  have htr := trdeg_nextField_add_one_of_hasPDegree hΩ F rfl σ rc e hvff hn hm hb.1
  exact ⟨hvff, hc.1, htr, fun x hx => (mem_valuationClosure w).1 (hl33 x hx), hrr, hdd, (mem_valuationClosure w).1 hU33, hD, hc.2, hrrU,
    hddU, htrans⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Polynomial

private theorem valuationHasSum_unique {Ω : Type u} [Field Ω] {w : Valuation Ω NNReal} {a : ℕ → Ω} {s t : Ω}
    (hs : ValuationHasSum w a s) (ht : ValuationHasSum w a t) : s = t := by
  by_contra hne
  have hpos : 0 < w (s - t) := (Valuation.pos_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨N1, h1⟩ := hs _ hpos
  obtain ⟨N2, h2⟩ := ht _ hpos
  have e : s - t = (s - ∑ j ∈ Finset.range (max N1 N2), a j) - (t - ∑ j ∈ Finset.range (max N1 N2), a j) := by
    ring
  have hle := Valuation.map_sub w (s - ∑ j ∈ Finset.range (max N1 N2), a j)
    (t - ∑ j ∈ Finset.range (max N1 N2), a j)
  rw [← e] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle (max_lt (h1 _ (le_max_left _ _)) (h2 _ (le_max_right _ _))))

theorem trdeg_adjoin_image_root_le_trdeg {Ω : Type u} [Field Ω] {A : Subring Ω} {s : Ω → Ω} {k k' : Subfield Ω}
    {L : IntermediateField k Ω} {E : IntermediateField k' Ω}
    (hm : ∀ f ∈ A, ∀ g ∈ A, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) (h1 : s 1 = 1)
    (hkA : ∀ x ∈ k, x ∈ A) (hAL : ∀ x ∈ A, x ∈ L) (hk' : ∀ x ∈ k, s x ∈ k')
    {ζ a1 : Ω} {N : ℕ} (hN : 0 < N) (ha1 : a1 ∈ A) (hζ : ζ ^ N = s a1)
    (hE : (E : Set Ω) = (IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) : Set Ω)) :
    Algebra.trdeg k' E ≤ Algebra.trdeg k L := by
  classical
  let σ0 : k →+* Ω := NextChart.twistOnGround k A s hkA hm h1
  let σk : k →+* k' := σ0.codRestrict k' (fun x => hk' x x.2)
  have hσ : ∀ c : k, ((σk c : k') : Ω) = s c := fun c => rfl
  have hmemE : ∀ z ∈ s '' (A : Set Ω) ∪ {ζ}, z ∈ E := fun z hz => by
    have : z ∈ (IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) : Set Ω) :=
      IntermediateField.subset_adjoin _ _ hz
    rw [← hE] at this; exact this
  let t : Set E := {y | (y : Ω) ∈ s '' (A : Set Ω)}
  let K : IntermediateField k' E := IntermediateField.adjoin k' t
  have halg : Algebra.IsAlgebraic K E := by
    let Cl := algebraicClosure K E
    have hle : IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) ≤ (Cl.restrictScalars k').map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      refine (IntermediateField.mem_map _).2 ⟨⟨z, hmemE z hz⟩, (IntermediateField.mem_restrictScalars _).2 ?_, rfl⟩
      rw [mem_algebraicClosure_iff]
      rcases hz with hz | hz
      · exact isAlgebraic_algebraMap (⟨⟨z, hmemE z (Or.inl hz)⟩, IntermediateField.subset_adjoin _ _ hz⟩ : K)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have hsa : (⟨s a1, hmemE _ (Or.inl ⟨a1, ha1, rfl⟩)⟩ : E) ∈ K :=
          IntermediateField.subset_adjoin _ _ ⟨a1, ha1, rfl⟩
        refine ⟨X ^ N - Polynomial.C (⟨_, hsa⟩ : K), X_pow_sub_C_ne_zero hN _, ?_⟩
        rw [map_sub, map_pow, aeval_X, aeval_C]
        apply Subtype.ext
        exact sub_eq_zero.2 hζ
    constructor
    intro x
    have hx : (x : Ω) ∈ IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) := by
      have : (x : Ω) ∈ (E : Set Ω) := x.2
      rw [hE] at this; exact this
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 (hle hx)
    have hyx' : y = x := Subtype.ext hyx
    subst hyx'
    exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hy)
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin k' t) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have : FaithfulSMul k' E := (faithfulSMul_iff_algebraMap_injective k' E).2 (algebraMap k' E).injective
  obtain ⟨u, hut, hu⟩ := exists_isTranscendenceBasis_subset (R := k') t
  have hcard : Cardinal.mk u = Algebra.trdeg k' E := hu.cardinalMk_eq_trdeg
  have hyind : AlgebraicIndependent k' (fun i : u => ((i : E) : Ω)) := hu.1.map' (f := E.val) Subtype.val_injective
  have hex : ∀ i : u, ∃ x, x ∈ (A : Set Ω) ∧ s x = ((i : E) : Ω) := fun i => hut i.2
  choose a ha hsa using hex
  have hyind' : AlgebraicIndependent k' (fun i : u => s (a i)) := by
    have e : (fun i : u => s (a i)) = fun i : u => ((i : E) : Ω) := funext hsa
    rw [e]; exact hyind
  have hσinj : Function.Injective (MvPolynomial.map (σ := u) σk) := MvPolynomial.map_injective _ σk.injective
  have hkey := InjectivityOnChart.aeval_mem_and_apply_aeval_eq_aeval_map (A := A) σk hσ hkA hm a (fun i => ha i)
  have haind : AlgebraicIndependent k a := algebraicIndependent_iff.2 fun P hP => by
    have h0 : s (MvPolynomial.aeval a P) = 0 := by rw [hP, InjectivityOnChart.map_zero hm]
    rw [(hkey P).2] at h0
    exact hσinj (by rw [(algebraicIndependent_iff.1 hyind') _ h0, map_zero])
  let a' : u → L := fun i => ⟨a i, hAL _ (ha i)⟩
  have ha'ind : AlgebraicIndependent k a' := AlgebraicIndependent.of_comp L.val (by exact haind)
  rw [← hcard]
  exact ha'ind.cardinalMk_le_trdeg

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_hasPDegree_nextField_add_one_le_of_folded {n : ℕ} (hΩ : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hH : StepHypotheses σ j a rc) (hf : rc.fold = true)
    (φ : σ.κ ≃+* nextGround σ.toUniformizationState rc)
    (hess : letI : Algebra (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) :=
       (nextField σ.toUniformizationState rc).toSubalgebra.algebra
     Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc)) :
    ∀ F : Subfield Ω, (F : Set Ω) = K₀ → ∃ n m : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) n ∧
      PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc).toSubfield m ∧ m + 1 ≤ n := by
  classical
  intro F hF
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e0, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hFp := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions.hasPDegree_valuationClosure_add_trdeg hΩ F hF σ he hd
  have : CharP (nextGround σ.toUniformizationState rc) p :=
    (nextGround σ.toUniformizationState rc).subtype.charP (nextGround σ.toUniformizationState rc).subtype.injective p
  have : CharP (nextField σ.toUniformizationState rc) p :=
    (algebraMap (nextField σ.toUniformizationState rc) Ω).charP (algebraMap (nextField σ.toUniformizationState rc) Ω).injective p
  have hke : PBasisAndFrobeniusFiniteness.HasPDegree p (nextGround σ.toUniformizationState rc) e0 := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
  letI : Algebra (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) :=
    (nextField σ.toUniformizationState rc).toSubalgebra.algebra
  letI : Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) := hess
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (nextField σ.toUniformizationState rc)
  have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc) (e0 + d') :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e0 d' hke hd'
  refine ⟨e0 + d + 1, e0 + d', hFp, h1, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -, hfd⟩ :=
    hH.2.2.1.1
  obtain ⟨S1p, hS1p, -, -, hj1, -, ha1, -, -, -, -, -, -, -, hsigS, hmul, hs1, hSa, -, -, -⟩ := hfd hf
  have hζ : rc.ζ ^ p ^ rc.j1 = rc.sig1 rc.a1 := valuationHasSum_unique hSa (hsigS _ ha1)
  have hk' : ∀ x ∈ rc.κ1, rc.sig1 x ∈ nextGround σ.toUniformizationState rc := fun x hx => by
    rw [nextGround, if_pos hf]; exact Subfield.subset_closure ⟨x, hx, rfl⟩
  have hAL : ∀ x ∈ S1p.ambientSubring, x ∈ rc.l1 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := (show x ∈ S1p.S.map rc.l1.val from hx)
    exact y.2
  have hE : ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω) =
      (IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (rc.sig1 '' (S1p.ambientSubring : Set Ω) ∪ {rc.ζ}) : Set Ω) := by
    show ((IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (nextFieldGenerators σ.toUniformizationState rc) : IntermediateField _ Ω) :
      Set Ω) = _
    rw [nextFieldGenerators, if_pos hf, hS1p]
    rfl
  have hle := trdeg_adjoin_image_root_le_trdeg (A := S1p.ambientSubring) (L := rc.l1) hmul hs1 (fun g hg => ground_mem_ambientSubring S1p ⟨g, hg⟩) hAL hk'
    (pow_pos (Fact.out : p.Prime).pos _) ha1 hζ hE
  have hl1 := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions.trdeg_foldBaseField_le σ j a rc hH
  have htr := σ.trdeg
  rw [hd] at htr
  have hdn : d = n := by
    have : ((d + 1 : ℕ) : Cardinal) = ((n + 1 : ℕ) : Cardinal) := by push_cast at htr ⊢; exact htr
    have := Nat.cast_injective this
    omega
  rw [hd'] at hle
  have h3 : (d' : Cardinal.{u}) ≤ n := hle.trans hl1
  have h4 : d' ≤ n := by exact_mod_cast h3
  omega

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def FoldTaylorInclusion {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  ∀ x ∈ rc.l1, x ∈ valuationClosure w (adjoinParameterField σ.toUniformizationState rc).toSubfield

variable (p) in
def FoldTaylorInclusionForAll : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → rc.fold = true → FoldTaylorInclusion p σ rc

variable (p) in
def FoldFieldConditions : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → rc.fold = true → HasNextFieldInvariants σ.toUniformizationState rc

theorem foldFieldConditions_of_foldTaylorInclusionForAll (h : FoldTaylorInclusionForAll.{u} p) : FoldFieldConditions.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  have hl1 := h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  have hζ : rc.ζ ∈ valuationClosure w (adjoinParameterField σ.toUniformizationState rc).toSubfield := by
    apply le_valuationClosure w
    apply (le_sup_left : nextField σ.toUniformizationState rc ≤ adjoinParameterField σ.toUniformizationState rc)
    apply IntermediateField.subset_adjoin
    rw [nextFieldGenerators, if_pos hf]
    exact Or.inr rfl
  obtain ⟨hT, hU⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions.baseField_and_U_mem_of_isClosedForValuation σ j a rc hH.2.2.1.1 (valuationClosure w (adjoinParameterField σ.toUniformizationState rc).toSubfield)
    (isClosedForValuation_valuationClosure w _) hl1 hζ
  obtain ⟨ι, -, -, -, -, -⟩ := exists_ringEquiv_nextGround_close σ j a rc hH.2.2 (nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2)
  have hess : Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -, hfd⟩ := hH.2.2.1.1
    obtain ⟨S1p, hS1p, -, -, -, -, -, -, -, -, -, -, -, -, -, hmul, hs1, -⟩ := hfd hf
    exact essFiniteType_nextField_of_folded σ.toUniformizationState rc hf S1p hS1p hmul hs1
  exact nextFieldConditions_of_folded hΩ hK σ j a rc hH hf ⟨hT, hU, exists_hasPDegree_nextField_add_one_le_of_folded hΩ σ j a rc hH hf (σ.ι.symm.trans ι) hess⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion
