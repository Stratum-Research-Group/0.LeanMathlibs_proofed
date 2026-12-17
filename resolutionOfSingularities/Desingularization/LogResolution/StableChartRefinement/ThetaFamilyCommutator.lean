import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ThetaLetterEstimates
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem exists_norm_thetaLetter_familyLetter_commutator_sub_le [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) {s s' : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1) (hpsi : ∀ l, additiveSystemValue p (TH.ψ t l) id s s' = 0)
    (u u₂ : Fin e → Ω) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' false).act ((Lt.φ' false t).act
      ((Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s) u₂) s' x - x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨θ, hθ, hXY⟩ := exists_norm_thetaLetter_familyLetter_comm_sub_le Lt hB hK hG TH t hs hs' hpsi u u₂
  set X := (Lt.Θ' true).act ((Lt.φ' true t).act (adjoinTuple K a).val u) s with hXdef
  set R := (Lt.Θ' true).act (adjoinTuple K a).val s' with hRdef
  set Y := (Lt.φ' true t).act R u₂ with hYdef
  have hΦ0 : IsIsometric ((Lt.φ' true t).act (adjoinTuple K a).val u) :=
    isIsometric_familyLetter_act Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)
  have hX : IsIsometric X := isIsometric_thetaLetter_act Lt hG TH true hΦ0 hs
  have hR : IsIsometric R := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs'
  obtain ⟨JR, hJR, hJRR⟩ := exists_isometric_algEquiv_extending hB hK hR
  have hY : IsIsometric Y := isIsometric_familyLetter_act Lt true t u₂ JR hJR hJRR
  obtain ⟨JX, hJX, hJXX⟩ := exists_isometric_algEquiv_extending hB hK hX
  obtain ⟨JY, hJY, hJYY⟩ := exists_isometric_algEquiv_extending hB hK hY
  set θ' := max θ (1 / 2)
  have hθ'0 : 0 < θ' := lt_max_of_lt_right (by norm_num)
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  set U := (Lt.φ' false t).act X u₂ with hUdef
  have hU : IsIsometric U := isIsometric_familyLetter_act Lt false t u₂ JX hJX hJXX
  have hU' : (Lt.φ' false t).act Y u₂ = R := by simpa using familyLetter_act_not_act Lt hB hK true t hR u₂ u₂
  have hw := isTrivialOn_of_isLargeHahnField hB
  have hUU : ∀ x : adjoinTuple K a, ‖U x - R x‖ ≤ θ' * ‖(x : Ω)‖ := by
    intro x
    rw [← hU', hUdef, familyLetter_act_apply Lt false t u₂ JX hJX hJXX, familyLetter_act_apply Lt false t u₂ JY hJY hJYY]
    simp only [Bool.false_eq_true, if_false]
    have hmem := toAlgEquiv_symm_mem_henselizationOver (FF t) (RelativeHenselization.mem_henselizationOver_of_mem x.2)
    have := norm_sub_le_of_mem_henselizationOver (adjoinTuple K a) (JY : Ω →ₐ[k] Ω) (JX : Ω →ₐ[k] Ω) hJY hJX hθ'0 hθ'1 (fun f hf => by
      change ‖JX f - JY f‖ ≤ θ' * ‖f‖
      rw [hJXX ⟨f, hf⟩, hJYY ⟨f, hf⟩]
      exact (hXY ⟨f, hf⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _ hmem
    have hg := norm_toAlgEquiv_ite_symm_apply (FF t) false (x : Ω)
    simp only [Bool.false_eq_true, if_false] at hg
    rw [hg] at this
    exact this
  have hNK : IsNear (R.comp (baseInclusion K a)) (U.comp (baseInclusion K a)) :=
    ⟨θ', hθ'1, fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hR]
      exact hUU _⟩
  rw [hRdef, thetaLetter_act_comp_baseInclusion Lt true hs'] at hNK
  simp only [if_true] at hNK
  have hΘK : Θ.act K.val s' = R.comp (baseInclusion K a) := by
    rw [hRdef, thetaLetter_act_comp_baseInclusion Lt true hs']; simp
  have hc := (TH.cont _ _ s' s' (preservesValuation_of_norm_apply_eq fun f => by rw [hΘK]; exact hR _) hNK hs'
    (fun i => by simp)).2
  rw [(TH.inv K.val s' preservesValuation_val hs').1] at hc
  have hW := isIsometric_thetaLetter_act Lt hG TH false hU hs'
  obtain ⟨θ₂, hθ₂, h2⟩ := exists_lt_one_norm_sub_le_of_nearK hG isIsometric_val (χ₂ := (Lt.Θ' false).act U s') (fun i => by
      rw [thetaLetter_act_tuple Lt false hU hs', hUdef, familyLetter_act_tuple Lt false t u₂ JX hJX hJXX, thetaLetter_act_tuple Lt true hΦ0 hs,
        familyLetter_act_tuple Lt true t u AlgEquiv.refl (fun _ => rfl) (fun _ => rfl)]) (by
      rw [val_comp_baseInclusion, thetaLetter_act_comp_baseInclusion_of_isIsometric Lt false hU hs']
      simpa using hc)
  exact ⟨θ₂, hθ₂, fun x => h2 x⟩

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
