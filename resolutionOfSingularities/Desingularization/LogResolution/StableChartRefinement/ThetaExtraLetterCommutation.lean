import Desingularization.LogResolution.StableChartRefinement.ThetaFamilyCommutator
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

theorem movesTo_update_of_isLetterOfFamily (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    {Φ : AutomorphismFamily κg K a} {j : Fin N} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} (hℓ : IsLetterOfFamily Φ j ℓ)
    (χ : adjoinTuple K a →ₐ[k] Ω) (hχ : IsIsometric χ) (hχa : ∀ i, χ ⟨a i, mem_adjoinTuple K a i⟩ = a i)
    {L₂ : IntermediateField k Ω} (hL : χ.fieldRange ≤ L₂) {c₀ : Ω} (hc : IsGaussTuple (normValuation Ω) L₂.val ![c₀] 1) :
    Φ.MovesTo true (Function.update a j c₀) (χ.comp (baseInclusion K a)) (ℓ.act (χ.comp (baseInclusion K a)) ![c₀]) := by
  set a' := Function.update a j c₀
  have hG' := isGaussTuple_update hG χ hχ hχa hL hc j
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => by simp) hG hχ.norm_comp_baseInclusion_apply hG'
  obtain ⟨J, hJ, hJψ⟩ := exists_isometric_algEquiv_extending hB hK h3
  have hMv : Φ.MovesTo true a' (χ.comp (baseInclusion K a)) (((J : Ω →ₐ[k] Ω).comp (Φ.g : Ω →ₐ[k] Ω)).comp K.val) := by
    refine ⟨J, hJ, fun f => ?_, fun i => ?_, fun f => by simp⟩
    · have := hJψ (baseInclusion K a f); rw [h1] at this; exact this
    · have := hJψ ⟨a i, mem_adjoinTuple K a i⟩; rw [h2] at this; exact this
  have e := hℓ.2.2.1 a' _ _ hχ.preservesValuation_comp_baseInclusion hMv
  have ea : a' j = c₀ := Function.update_self j c₀ a
  rw [ea] at e
  rw [← e]
  exact hMv

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem exists_norm_thetaLetter_extraLetter_comm_sub_le (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) {L₂ : IntermediateField k Ω}
    (hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂) (hL2 : ((Lt.Θ' true).act (adjoinTuple K a).val s).fieldRange ≤ L₂)
    (hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖(Lt.Θ' true).act ((Lt.A' l).act (adjoinTuple K a).val c) s x -
      (Lt.A' l).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨t, j, hlet⟩ := hℓ l
  have hQs := isIsometric_thetaLetter_act Lt hG TH true isIsometric_val hs
  have hAc := isIsometric_extraLetter_act Lt hG hℓ l isIsometric_val hc
  have hX := isIsometric_thetaLetter_act Lt hG TH true hAc hs
  have hY := isIsometric_extraLetter_act Lt hG hℓ l hQs hc
  have hM1 := movesTo_update_of_isLetterOfFamily hB hK hG hlet (adjoinTuple K a).val isIsometric_val (fun _ => rfl) hL1 hc0
  have hM2 := movesTo_update_of_isLetterOfFamily hB hK hG hlet _ hQs (fun i => thetaLetter_act_tuple Lt true isIsometric_val hs i) hL2 hc0
  rw [val_comp_baseInclusion] at hM1
  rw [thetaLetter_act_comp_baseInclusion Lt true hs] at hM2
  simp only [if_true] at hM2
  have hN := TH.comm t hlet.1 K.val _ s _ _ preservesValuation_val hs hM1 hM2
  refine exists_lt_one_norm_sub_le_of_nearK hG hY (fun i => ?_) ?_
  · rw [extraLetter_act_tuple Lt l hQs hc, thetaLetter_act_tuple Lt true isIsometric_val hs, thetaLetter_act_tuple Lt true hAc hs, extraLetter_act_tuple Lt l isIsometric_val hc]
  · have e1 : ((Lt.Θ' true).act ((Lt.A' l).act (adjoinTuple K a).val c) s).comp (baseInclusion K a) =
        Θ.act ((ℓA l).act K.val ![c ⟨0, Lt.he⟩]) s := by
      rw [thetaLetter_act_comp_baseInclusion_of_isIsometric Lt true hAc hs]
      simp only [if_true]
      congr 1
      ext f
      rw [AlgHom.comp_apply, extraLetter_act_baseInclusion Lt l isIsometric_val hc, val_comp_baseInclusion]
    have e2 : ((Lt.A' l).act ((Lt.Θ' true).act (adjoinTuple K a).val s) c).comp (baseInclusion K a) =
        (ℓA l).act (Θ.act K.val s) ![c ⟨0, Lt.he⟩] := by
      ext f
      rw [AlgHom.comp_apply, extraLetter_act_baseInclusion Lt l hQs hc, thetaLetter_act_comp_baseInclusion Lt true hs]
      simp
    rw [e1, e2]
    exact nearK_symm hN

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
