import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansionsUnitCoeff
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem boundAtNonunitCenter_of_rankConditionTransportsToCube (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hch : ChainProperties vk) (htor : TorusPresentationProperties vk) (hA : CoeffSpanProperties vk)
    (hadd : RankConditionAppendTranscendental vk) (h1 : BallCodimRankConditions.CodimRankAtBallPoint vk) (h2 : BallCodimRankConditions.RankConditionTransportsToCube vk) (h3 : BallCodimRankConditions.BallPresentationCoeffSmall vk) (h5 : BallCodimRankConditions.AppendedPairTranscendenceHypotheses vk) :
    CodimLEAtOfBallCoeffEqIdealNorm vk := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt hyp
  obtain ⟨y, hy, hdom, f, hf, hbound, p₀, hp₀, d, hd, hdeq⟩ := hyp
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpb := hball z hz p hp
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  have hy1 := h1 A B i T N s V C c J' m hset hcod y hy
  obtain ⟨hTm, l, hl, ρ, n, uu, n', uu', htr, hcond, hrank, hsmall⟩ :=
    h2 A B i T N s V C c J' m hset y hy z hz hdom hy1
  obtain ⟨n₀, u₀, n₀', u₀', hn₀, hn₀', hu₀, hu₀', hU₀, hU₀', hCenterCoeffBounds⟩ :=
    h5 A B i T N s V C c J' c' mb E l p hset hM' hball hE hEpr u hu z hz hcz hT hl hp y hy hdom f hf hbound
      p₀ hp₀ d hd hdeq
  obtain ⟨hF₀, hG₀, hbz, hcross⟩ := hCenterCoeffBounds
  have hTz : T ∈ z := hTm.1
  have hR1 := hadd z hzl _ _ _ _ hrank hF₀ hG₀ hbz hcross
  have hdiff : ∀ (n₁ u₁ : Fin ρ → B.K), (∀ a, BallCodimRankConditions.IsImageWitnessOrCubeVariable i A.boundaryIdeal y T (n₁ a) (u₁ a)) →
      (∀ a, n₁ a ∈ monomials (pullback C.X C.π) z) → ∀ (F₀ : MvPowerSeries ((expansionOfList l).σ ⊕ Fin p.N) B.K) a dd,
      coeff dd (Fin.append (fun a => MvPowerSeries.C (n₁ a)⁻¹ * composeExpansions (expansionOfList l).τ p.τ (n₁ a * u₁ a)) (fun _ : Fin 1 => F₀) a -
        Fin.append (fun a => rename Sum.inl (MvPowerSeries.C (n₁ a)⁻¹ * (expansionOfList l).τ (n₁ a * u₁ a)))
          (fun _ : Fin 1 => F₀) a) ∈ nonunitsIn z := by
    intro n₁ u₁ hs hm F₀ a dd
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left]
      exact coeff_composeExpansions_sub_rename_inl_mem_nonunitsIn (expansionOfList l).τ p.τ p.id0 (n₁ a) (n₁ a * u₁ a)
        (coeff_expansionOfList_mem_nonunitsIn_of_isBallLocalization hb hM hch hA h3 hset hz hT hTm hy hdom hl hpb (hs a) (hm a)) dd
    · simp only [Fin.append_right, sub_self, map_zero]
      exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  have hR2 := reductionsAlgebraicallyIndependent_of_sub_mem_nonunitsIn hb hzl _ _ _ _ hR1
    (hdiff n uu (fun a => (hsmall a).1) (fun a => (hcond a).1) _)
    (hdiff n' uu' (fun a => (hsmall a).2) (fun a => (hcond a).2.1) _)
  have hIndepRenamed := reductionsAlgebraicallyIndependent_renameEquiv (wordAppendVarsEquiv p l).symm _ _ hR2
  refine ⟨l ++ [p], isPresentationWordAt_append htor hM' hl hp, ρ + 1, Fin.append n (fun _ => n₀), Fin.append uu (fun _ => u₀),
    Fin.append n' (fun _ => n₀'), Fin.append uu' (fun _ => u₀'), ?_, ?_, ?_⟩
  · rw [show ρ + 1 + m = ρ + (m + 1) by omega]; exact htr
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left, expansionOfList_append_singleton]
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hcond a
      exact ⟨h1', h2', h3', h4', hasUnitCoeff_renameEquiv _ (hasUnitCoeff_composeExpansions _ _ p.id0 _ h5'), hasUnitCoeff_renameEquiv _ (hasUnitCoeff_composeExpansions _ _ p.id0 _ h6')⟩
    · simp only [Fin.append_right, expansionOfList_append_singleton]
      exact ⟨hn₀, hn₀', hu₀, hu₀', hasUnitCoeff_renameEquiv _ hU₀, hasUnitCoeff_renameEquiv _ hU₀'⟩
  · convert hIndepRenamed using 1
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, expansionOfList_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, expansionOfList_append_singleton, renameEquiv_C_mul]
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, expansionOfList_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, expansionOfList_append_singleton, renameEquiv_C_mul]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
