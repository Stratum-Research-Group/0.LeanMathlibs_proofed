import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseCommutators
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem isTranslate_letter_act_update (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    {Φ : ParameterFamily K a} {j : Fin N} {ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (hℓ : IsLetterOfFamily Φ j ℓ)
    (χ : adjoinParams K a →ₐ[k] Ω) (hχ : IsIsometric χ) (hχa : ∀ i, χ ⟨a i, mem_adjoinParams K a i⟩ = a i)
    {L₂ : IntermediateField k Ω} (hL : χ.fieldRange ≤ L₂) {c₀ : Ω} (hc : IsGaussTuple (normValuation Ω) L₂.val ![c₀] 1) :
    Φ.IsTranslate true (Function.update a j c₀) (χ.comp (baseInclusion K a)) (ℓ.act (χ.comp (baseInclusion K a)) ![c₀]) := by
  set a' := Function.update a j c₀
  have hG' := isGaussTuple_update hG χ hχ hχa hL hc j
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl
    (fun _ => by simp) hG hχ.norm_comp_baseInclusion hG'
  obtain ⟨J, hJ, hJψ⟩ := exists_algEquiv_norm_eq_extending hB hK h3
  have hMv : Φ.IsTranslate true a' (χ.comp (baseInclusion K a)) (((J : Ω →ₐ[k] Ω).comp (Φ.g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJψ (baseInclusion K a f); rw [h1] at this; exact this
    · have := hJψ ⟨a i, mem_adjoinParams K a i⟩; rw [h2] at this; exact this
  have e := hℓ.2.2 a' _ _ hχ.preservesValuation_comp hMv
  have ea : a' j = c₀ := Function.update_self j c₀ a
  rw [ea] at e
  rw [← e]
  exact hMv

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

theorem exists_close_thetaLetter_extendedLetter_comm (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinParams K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinParams K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.A' l).act (adjoinParams K a).val c) s x -
      (Lt.A' l).act ((Lt.Θ' true).act (adjoinParams K a).val s) c x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨t, j, hlet⟩ := hℓ l
  have hQs := isometric_thetaAct Lt hG TH true isometric_val hs
  have hAc := isometric_letterAct Lt hG hℓ l isometric_val hc
  have hX := isometric_thetaAct Lt hG TH true hAc hs
  have hY := isometric_letterAct Lt hG hℓ l hQs hc
  have hM1 := isTranslate_letter_act_update hB hK hG hlet (adjoinParams K a).val isometric_val (fun _ => rfl) hL1 hc0
  have hM2 := isTranslate_letter_act_update hB hK hG hlet _ hQs (fun i => thetaAct_param Lt true isometric_val hs i) hL2 hc0
  rw [val_comp_baseInclusion] at hM1
  rw [thetaLetter_act_val_comp_baseInclusion Lt true hs] at hM2
  simp only [if_true] at hM2
  have hN := TH.comm t hlet.1 K.val _ s _ _ preservesValuation_val hs hM1 hM2
  refine exists_close_of_isClose_comp_baseInclusion hG hY (fun i => ?_) ?_
  · rw [letterAct_param Lt l hQs hc, thetaAct_param Lt true isometric_val hs, thetaAct_param Lt true hAc hs, letterAct_param Lt l isometric_val hc]
  · have e1 : ((Lt.Θ' true).act ((Lt.A' l).act (adjoinParams K a).val c) s).comp (baseInclusion K a) =
        Θ.act ((ℓA l).act K.val ![c ⟨0, Lt.he⟩]) s := by
      rw [thetaLetter_act_comp_baseInclusion Lt true hAc hs]
      simp only [if_true]
      congr 1
      ext f
      rw [AlgHom.comp_apply, letterAct_baseInclusion Lt l isometric_val hc, val_comp_baseInclusion]
    have e2 : ((Lt.A' l).act ((Lt.Θ' true).act (adjoinParams K a).val s) c).comp (baseInclusion K a) =
        (ℓA l).act (Θ.act K.val s) ![c ⟨0, Lt.he⟩] := by
      ext f
      rw [AlgHom.comp_apply, letterAct_baseInclusion Lt l hQs hc, thetaLetter_act_val_comp_baseInclusion Lt true hs]
      simp
    rw [e1, e2]
    exact isClose_symm hN

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
