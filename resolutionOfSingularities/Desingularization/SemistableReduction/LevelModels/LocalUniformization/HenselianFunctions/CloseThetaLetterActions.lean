import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LowerTermsEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem preservesValuation_val : PreservesValuation (normValuation Ω) K.val := preservesValuation_of_norm_eq fun _ => rfl

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

theorem thetaLetter_act_val_comp_baseInclusion (b : Bool) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act (adjoinParams K a).val s).comp (baseInclusion K a) = (if b then Θ else Θi).act K.val s := by
  ext f
  rw [AlgHom.comp_apply, thetaAct_baseInclusion Lt b isometric_val hs, val_comp_baseInclusion]

theorem thetaLetter_act_comp_baseInclusion (b : Bool) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act P s).comp (baseInclusion K a) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s := by
  ext f
  rw [AlgHom.comp_apply, thetaAct_baseInclusion Lt b hP hs]

theorem exists_close_thetaLetter_act_act_add (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) {s c : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.Θ' true).act (adjoinParams K a).val s) c x -
      (Lt.Θ' true).act (adjoinParams K a).val (s + c) x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs i) (hc i))
  have h1 := isometric_thetaAct Lt hG TH true isometric_val hsc
  have hX := isometric_thetaAct Lt hG TH true isometric_val hs
  refine exists_close_of_isClose_comp_baseInclusion hG h1 (fun i => ?_) ?_
  · rw [thetaAct_param Lt true isometric_val hsc, thetaAct_param Lt true hX hc, thetaAct_param Lt true isometric_val hs]
  · rw [thetaLetter_act_val_comp_baseInclusion Lt true hsc, thetaLetter_act_comp_baseInclusion Lt true hX hc, thetaLetter_act_val_comp_baseInclusion Lt true hs]
    simp only [if_true]
    exact isClose_symm (TH.add K.val s c preservesValuation_val hs hc)

theorem familyLetter_act_val_comp_baseInclusion (t : Fin n) (u : Fin e → Ω) :
    ((Lt.φ' true t).act (adjoinParams K a).val u).comp (baseInclusion K a) = ((FF t).g : Ω →ₐ[k] Ω).comp K.val := by
  ext f
  rw [AlgHom.comp_apply, familyAct_apply Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  rfl

theorem exists_close_thetaLetter_familyLetter_comm (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s s' = 0) (u u' : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.φ' true t).act (adjoinParams K a).val u) s x -
      (Lt.φ' true t).act ((Lt.Θ' true).act (adjoinParams K a).val s') u' x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinParams K a).val u) :=
    isometric_familyAct Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX := isometric_thetaAct Lt hG TH true hΦ0 hs
  have hR := isometric_thetaAct Lt hG TH true isometric_val hs'
  obtain ⟨J, hJ, hJR⟩ := exists_algEquiv_norm_eq_extending hB hK hR
  have hY := isometric_familyAct Lt true t u' J hJ hJR
  have hMv1 : (FF t).IsTranslate true a K.val (((FF t).g : Ω →ₐ[k] Ω).comp K.val) :=
    ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => by simp⟩
  have hMv2 : (FF t).IsTranslate true a (Θ.act K.val s') (((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJR (baseInclusion K a f)
      rw [thetaAct_baseInclusion Lt true isometric_val hs', val_comp_baseInclusion] at this
      simpa using this
    · have := hJR ⟨a i, mem_adjoinParams K a i⟩
      rw [thetaAct_param Lt true isometric_val hs'] at this
      exact this
  have hN := TH.ψ_near t (Sum.elim s s') (fun i => by cases i <;> simp [hs, hs'])
    (fun l => by
      have : additiveSystemValue p (TH.ψ t l) id (Sum.elim s s' ∘ Sum.inl) (Sum.elim s s' ∘ Sum.inr) = 0 := hpsi l
      rw [this, norm_zero]; exact zero_lt_one) _ _ hMv1 hMv2
  refine exists_close_of_isClose_comp_baseInclusion hG hY (fun i => ?_) ?_
  · rw [familyAct_param Lt true t u' J hJ hJR, thetaAct_param Lt true isometric_val hs', thetaAct_param Lt true hΦ0 hs,
      familyAct_param Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  · have e1 : ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinParams K a).val u) s).comp (baseInclusion K a) =
        Θ.act (((FF t).g : Ω →ₐ[k] Ω).comp K.val) s := by
      rw [thetaLetter_act_comp_baseInclusion Lt true hΦ0 hs, familyLetter_act_val_comp_baseInclusion Lt t u]; rfl
    have e2 : ((Lt.φ' true t).act ((Lt.Θ' true).act (adjoinParams K a).val s') u').comp (baseInclusion K a) =
        ((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val := by
      ext f
      rw [AlgHom.comp_apply, familyAct_apply Lt true t u' J hJ hJR]
      rfl
    rw [e1, e2]
    exact isClose_symm hN

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
