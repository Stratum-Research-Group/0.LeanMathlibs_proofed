import Desingularization.SemistableReduction.StableCharts.FamilyLowerTerms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem isOverValuation_val : IsOverValuation (normValuation Ω) K.val := isOverValuation_of_norm_eq fun _ => rfl

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem thetaLetter_act_val_comp_inclusionAdjoin (b : Bool) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act (adjoinTuple K a).val s).comp (inclusionAdjoin K a) = (if b then Θ else Θi).act K.val s := by
  ext f
  rw [AlgHom.comp_apply, thetaLetter_act_inclusionAdjoin Lt b isIsometric_val hs, val_comp_inclusionAdjoin]

theorem thetaLetter_act_comp_inclusionAdjoin (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ((Lt.Θ' b).act P s).comp (inclusionAdjoin K a) = (if b then Θ else Θi).act (P.comp (inclusionAdjoin K a)) s := by
  ext f
  rw [AlgHom.comp_apply, thetaLetter_act_inclusionAdjoin Lt b hP hs]

theorem exists_norm_thetaLetter_twice_sub_add_le (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) {s c : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c x -
      (Lt.Θ' true).act (adjoinTuple K a).val (s + c) x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs i) (hc i))
  have h1 := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hsc
  have hX := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs
  refine exists_norm_sub_le_of_isNear hG h1 (fun i => ?_) ?_
  · rw [thetaLetter_act_tuple Lt true isIsometric_val hsc, thetaLetter_act_tuple Lt true hX hc, thetaLetter_act_tuple Lt true isIsometric_val hs]
  · rw [thetaLetter_act_val_comp_inclusionAdjoin Lt true hsc, thetaLetter_act_comp_inclusionAdjoin Lt true hX hc, thetaLetter_act_val_comp_inclusionAdjoin Lt true hs]
    simp only [if_true]
    exact isNear_symm (TH.add K.val s c isOverValuation_val hs hc)

theorem familyLetter_act_val_comp_inclusionAdjoin (t : Fin n) (u : Fin e → Ω) :
    ((Lt.φ' true t).act (adjoinTuple K a).val u).comp (inclusionAdjoin K a) = ((FF t).g : Ω →ₐ[k] Ω).comp K.val := by
  ext f
  rw [AlgHom.comp_apply, familyLetter_act_apply Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  rfl

theorem exists_norm_thetaLetter_familyLetter_comm_le (hB : LargeField k Ω) (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, evalAdditiveSystem p (TH.ψ t l) id s s' = 0) (u u' : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s x -
      (Lt.φ' true t).act ((Lt.Θ' true).act (adjoinTuple K a).val s') u' x‖ ≤ θ * ‖(x : Ω)‖ := by
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinTuple K a).val u) :=
    isIsometric_familyLetter_act Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX := isIsometric_thetaLetter_act Lt hG TH true hΦ0 hs
  have hR := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs'
  obtain ⟨J, hJ, hJR⟩ := exists_isometric_algEquiv_extending hB hK hR
  have hY := isIsometric_familyLetter_act Lt true t u' J hJ hJR
  have hMv1 : (FF t).Moves true a K.val (((FF t).g : Ω →ₐ[k] Ω).comp K.val) :=
    ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => by simp⟩
  have hMv2 : (FF t).Moves true a (Θ.act K.val s') (((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJR (inclusionAdjoin K a f)
      rw [thetaLetter_act_inclusionAdjoin Lt true isIsometric_val hs', val_comp_inclusionAdjoin] at this
      simpa using this
    · have := hJR ⟨a i, apply_mem_adjoinTuple K a i⟩
      rw [thetaLetter_act_tuple Lt true isIsometric_val hs'] at this
      exact this
  have hN := TH.ψ_near t (Sum.elim s s') (fun i => by cases i <;> simp [hs, hs'])
    (fun l => by
      have : evalAdditiveSystem p (TH.ψ t l) id (Sum.elim s s' ∘ Sum.inl) (Sum.elim s s' ∘ Sum.inr) = 0 := hpsi l
      rw [this, norm_zero]; exact zero_lt_one) _ _ hMv1 hMv2
  refine exists_norm_sub_le_of_isNear hG hY (fun i => ?_) ?_
  · rw [familyLetter_act_tuple Lt true t u' J hJ hJR, thetaLetter_act_tuple Lt true isIsometric_val hs', thetaLetter_act_tuple Lt true hΦ0 hs,
      familyLetter_act_tuple Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]
  · have e1 : ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s).comp (inclusionAdjoin K a) =
        Θ.act (((FF t).g : Ω →ₐ[k] Ω).comp K.val) s := by
      rw [thetaLetter_act_comp_inclusionAdjoin Lt true hΦ0 hs, familyLetter_act_val_comp_inclusionAdjoin Lt t u]; rfl
    have e2 : ((Lt.φ' true t).act ((Lt.Θ' true).act (adjoinTuple K a).val s') u').comp (inclusionAdjoin K a) =
        ((J : Ω →ₐ[k] Ω).comp ((FF t).g : Ω →ₐ[k] Ω)).comp K.val := by
      ext f
      rw [AlgHom.comp_apply, familyLetter_act_apply Lt true t u' J hJ hJR]
      rfl
    rw [e1, e2]
    exact isNear_symm hN

end

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
