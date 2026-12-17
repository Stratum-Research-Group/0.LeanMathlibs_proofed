import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormWordExpansion
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt isDomain v_le_of_v_coeff_le_real exists_isPowerSeriesEval exists_lt_v_of_isPowerSeriesEval)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def GaussNormEqSupOpenMovesOfIntegral (V : PerfectCompleteValuation p O) : Prop := ∀ (kb K : Type u) [Field kb] [Field K] [Algebra kb K]
  (A : Subalgebra kb K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K) (ζ : TiltPoint V kb K) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K),
  (hA : A ≤ ζ.R) → (∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c) →
  LiesOverSeminormPoint ζ w → (∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) →
  ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (q.τ f) = sSup {t | ∃ ζ', IsOpenMove V A q ζ ζ' ∧ t = ζ'.seminorm f}

theorem gauss_le_sSup_openMoves (V : PerfectCompleteValuation p O) : GaussNormEqSupOpenMovesOfIntegral V := by
  intro kb K _ _ _ A q ζ w hA hO hw hco f hf
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = expansionSeries V A q ζ hA hO hco ⟨f, hf⟩ := ⟨_, rfl⟩
  have hwv : ∀ d, w.v (coeff d (q.τ f)) = V.v (coeff d F) := by
    intro d
    have hd : coeff d (q.τ f) ∈ ζ.R := hA (hco f hf d)
    have key := coeff_expansionSeries V A q ζ hA hO hco ⟨f, hf⟩ d hd
    rw [← hF] at key
    rw [hw.2]
    unfold TiltPoint.seminorm
    rw [dif_pos hd, ← key, ExistsChartFormOfTiltPoint.norm_algebraMap]
  have hgauss : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (q.τ f) = ⨆ d, (V.v (coeff d F) : ℝ) := by
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm; simp_rw [hwv]
  have hbdd : BddAbove (Set.range fun d => (V.v (coeff d F) : ℝ)) :=
    ⟨1, by rintro _ ⟨d, rfl⟩; exact_mod_cast V.le_one _⟩
  have hle : ∀ t ∈ {t | ∃ ζ', IsOpenMove V A q ζ ζ' ∧ t = ζ'.seminorm f},
      t ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (q.τ f) := by
    rintro t ⟨ζ', ⟨-, hA', -, a, ψ, ha, hψ, hc⟩, rfl⟩
    obtain ⟨c, hc1, hc2⟩ := hc f hf
    have hcF : c = F := by
      ext d
      apply ExistsChartFormOfTiltPoint.inj
      have key := coeff_expansionSeries V A q ζ hA hO hco ⟨f, hf⟩ d (hA (hco f hf d))
      rw [← hF] at key
      rw [← hc1 d (hA (hco f hf d)), key]
    unfold TiltPoint.seminorm
    rw [dif_pos (hA' hf), hc2, ExistsChartFormOfTiltPoint.norm_algebraMap, hcF, hgauss]
    exact v_le_of_v_coeff_le_real V ψ hψ.2.1 F _ fun d => le_ciSup hbdd d
  obtain ⟨ψ0, hψ0⟩ := exists_isPowerSeriesEval V (fun _ : Fin q.N => (0 : O)) (fun _ => by simp)
  obtain ⟨ζ0, hζ0, -⟩ := exists_isOpenMove_seminorm_eq V A q ζ hA hO hco _ ψ0 (fun _ => by simp) hψ0
  have hne : ({t | ∃ ζ', IsOpenMove V A q ζ ζ' ∧ t = ζ'.seminorm f} : Set ℝ).Nonempty :=
    ⟨_, ζ0, hζ0, rfl⟩
  have hSbdd : BddAbove {t | ∃ ζ', IsOpenMove V A q ζ ζ' ∧ t = ζ'.seminorm f} := ⟨_, hle⟩
  apply le_antisymm
  · rw [hgauss]
    apply le_of_forall_lt
    intro x hx
    obtain ⟨d0, hd0⟩ := exists_lt_of_lt_ciSup hx
    obtain ⟨a, ha, hgen⟩ := exists_lt_v_of_isPowerSeriesEval V F d0 x hd0
    obtain ⟨ψ, hψ⟩ := exists_isPowerSeriesEval V a ha
    obtain ⟨ζ', hζ', hv⟩ := exists_isOpenMove_seminorm_eq V A q ζ hA hO hco a ψ ha hψ
    have hmem : ζ'.seminorm f ∈ {t | ∃ ζ', IsOpenMove V A q ζ ζ' ∧ t = ζ'.seminorm f} := ⟨ζ', hζ', rfl⟩
    have hv' : ζ'.seminorm f = V.v (ψ F) := by rw [hF]; exact hv ⟨f, hf⟩
    exact lt_of_lt_of_le (by rw [hv']; exact hgen ψ hψ) (le_csSup hSbdd hmem)
  · exact csSup_le hne hle

section
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormWordLeSupOpenMoves
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
theorem gauss_word_presentation_le_sSup (hS : GaussNormEqSupOpenMovesOfIntegral V) (A : Subalgebra kb K) (l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K))
    (hl : ∀ q ∈ l, ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) :
    ∀ (ζ : TiltPoint V kb K) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K), IsIntegralOnChart A ζ → LiesOverSeminormPoint ζ w →
    ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) ≤ sSup (openMoveValues V A l ζ f) := by
  induction l with
  | nil =>
    classical
    intro ζ w h hw f hf
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
    refine ciSup_le fun d => ?_
    show w.v (coeff d (C f)) ≤ _
    rw [hw.2, coeff_C]
    split_ifs
    · exact seminorm_le_sSup_openMoveValues h hf
    · rw [seminorm_zero]; exact sSup_openMoveValues_nonneg h hf
  | cons q l ih =>
    intro ζ w h hw f hf
    have hl' : ∀ q' ∈ l, ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q'.τ f) :=
      fun q' hq' => hl q' (List.mem_cons.2 (Or.inr hq'))
    have hq := hl q (List.mem_cons.2 (Or.inl rfl))
    have hbw : ∀ x ∈ A, w.v x ≤ 1 := fun x hx => (hw.2 x).trans_le (h.seminorm_le_one hx)
    show (⨆ d : (Fin q.N ⊕ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).σ) →₀ ℕ,
      w.v (coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion q.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f))) ≤ _
    refine ciSup_le fun d => ?_
    rw [coeff_compExpansion]
    have hgA : coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) ∈ A :=
      hasCoeffsIn_wordExpansion l hl' f hf _
    have hG := hS kb K A q ζ w h.1 h.2 hw hq _ hgA
    refine (apply_coeff_le_gaussNorm w hbw _ (hq _ hgA) _).trans (hG.trans_le ?_)
    refine Real.sSup_le ?_ (sSup_openMoveValues_nonneg h hf)
    rintro t ⟨ζ', hm, rfl⟩
    have h' := IsIntegralOnChart.of_isOpenMove hm
    calc ζ'.seminorm (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f))
        ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm (toSeminormPoint A ζ' h') ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) :=
          apply_coeff_le_gaussNorm (toSeminormPoint A ζ' h') (fun x hx => h'.seminorm_le_one hx) _ (hasCoeffsIn_wordExpansion l hl' f hf) _
      _ ≤ sSup (openMoveValues V A l ζ' f) := ih hl' ζ' _ h' (liesOverSeminormPoint_toSeminormPoint A ζ' h') f hf
      _ ≤ sSup (openMoveValues V A (q :: l) ζ f) := by
          refine csSup_le_csSup (bddAbove_openMoveValues h hf) ⟨ζ'.seminorm f, ζ', Relation.ReflTransGen.refl, rfl⟩ ?_
          rintro t ⟨ζ'', hr, rfl⟩
          refine ⟨ζ'', Relation.ReflTransGen.head ⟨q, List.mem_cons.2 (Or.inl rfl), hm⟩ ?_, rfl⟩
          exact reflTransGen_isOpenMove_cons q hr

end

end ResidueFieldGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
