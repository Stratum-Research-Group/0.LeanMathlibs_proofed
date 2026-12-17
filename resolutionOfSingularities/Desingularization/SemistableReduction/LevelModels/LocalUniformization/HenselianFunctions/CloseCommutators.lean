import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseThetaLetterActions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

theorem exists_close_commutator_thetaLetter_familyLetter [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s s' = 0)
    (u u₂ : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' false).act ((Lt.φ' false t).act
      ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinParams K a).val u) s) u₂) s' x - x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨θ, hθ, hXY⟩ := exists_close_thetaLetter_familyLetter_comm Lt hB hK hG TH t hs hs' hpsi u u₂
  set X := (Lt.Θ' true).act ((Lt.φ' true t).act (adjoinParams K a).val u) s with hXdef
  set R := (Lt.Θ' true).act (adjoinParams K a).val s' with hRdef
  set Y := (Lt.φ' true t).act R u₂ with hYdef
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinParams K a).val u) :=
    isometric_familyAct Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX : IsIsometric X := isometric_thetaAct Lt hG TH true hΦ0 hs
  have hR : IsIsometric R := isometric_thetaAct Lt hG TH true isometric_val hs'
  obtain ⟨JR, hJR, hJRR⟩ := exists_algEquiv_norm_eq_extending hB hK hR
  have hY : IsIsometric Y := isometric_familyAct Lt true t u₂ JR hJR hJRR
  obtain ⟨JX, hJX, hJXX⟩ := exists_algEquiv_norm_eq_extending hB hK hX
  obtain ⟨JY, hJY, hJYY⟩ := exists_algEquiv_norm_eq_extending hB hK hY
  set θ' := max θ (1 / 2)
  have hθ'0 : 0 < θ' := lt_max_of_lt_right (by norm_num)
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  set U := (Lt.φ' false t).act X u₂ with hUdef
  have hU : IsIsometric U := isometric_familyAct Lt false t u₂ JX hJX hJXX
  have hU' : (Lt.φ' false t).act Y u₂ = R := by simpa using familyAct_not_familyAct Lt hB hK true t hR u₂ u₂
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hUU : ∀ x : adjoinParams K a, ‖U x - R x‖ ≤ θ' * ‖(x : Ω)‖ := by
    intro x
    rw [← hU', hUdef, familyAct_apply Lt false t u₂ JX hJX hJXX, familyAct_apply Lt false t u₂ JY hJY hJYY]
    simp only [Bool.false_eq_true, if_false]
    have hmem := aut_symm_mem_henselization (FF t) (mem_henselization_self hw (adjoinParams K a) x.2)
    have := norm_sub_le_on_henselization (adjoinParams K a) (JY : Ω →ₐ[k] Ω) (JX : Ω →ₐ[k] Ω) hJY hJX hθ'0 hθ'1 (fun f hf => by
      change ‖JX f - JY f‖ ≤ θ' * ‖f‖
      rw [hJXX ⟨f, hf⟩, hJYY ⟨f, hf⟩]
      exact (hXY ⟨f, hf⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _ hmem
    have hg := norm_familyMap_apply (FF t) false (x : Ω)
    simp only [Bool.false_eq_true, if_false] at hg
    rw [hg] at this
    exact this
  have hNK : IsClose (R.comp (baseInclusion K a)) (U.comp (baseInclusion K a)) :=
    ⟨θ', hθ'1, fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hR]
      exact hUU _⟩
  rw [hRdef, thetaLetter_act_val_comp_baseInclusion Lt true hs'] at hNK
  simp only [if_true] at hNK
  have hΘK : Θ.act K.val s' = R.comp (baseInclusion K a) := by
    rw [hRdef, thetaLetter_act_val_comp_baseInclusion Lt true hs']; simp
  have hc := (TH.cont _ _ s' s' (preservesValuation_of_norm_eq fun f => by rw [hΘK]; exact hR _) hNK hs'
    (fun i => by simp)).2
  rw [(TH.inv K.val s' preservesValuation_val hs').1] at hc
  have hW := isometric_thetaAct Lt hG TH false hU hs'
  obtain ⟨θ₂, hθ₂, h2⟩ := exists_close_of_isClose_comp_baseInclusion hG isometric_val (χ₂ := (Lt.Θ' false).act U s') (fun i => by
      rw [thetaAct_param Lt false hU hs', hUdef, familyAct_param Lt false t u₂ JX hJX hJXX, thetaAct_param Lt true hΦ0 hs,
        familyAct_param Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]) (by
      rw [val_comp_baseInclusion, thetaLetter_act_comp_baseInclusion Lt false hU hs']
      simpa using hc)
  exact ⟨θ₂, hθ₂, fun x => h2 x⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
