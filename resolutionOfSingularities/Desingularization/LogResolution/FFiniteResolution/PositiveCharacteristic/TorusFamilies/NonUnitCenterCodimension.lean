import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PresentationWordAppend
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codAtOfNotIsUnitCenter_of_modelProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (htor : TorusPresentationProperties k) (hA : PowerSeriesMapProperties k)
    (hadd : RatiosAlgIndependentAppendRatio k) (h1 : BallRankConditions.RankConditionAtBallPoint k) (h2 : BallRankConditions.RankConditionTransport k) (h3 : BallRankConditions.BallPresentationCoeffSmall k) (h5 : BallRankConditions.AdjoinedPairTranscendental k) :
    RankCodimAtCenterOfNotIsUnitIn k := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt hyp
  obtain ⟨y, hy, hdom, f, hf, hbound, p₀, hp₀, d, hd, hdeq⟩ := hyp
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpb := hball z hz p hp
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  have hy1 := h1 A B i T N s V C c J' m hset hcod y hy
  obtain ⟨hTm, ⟨mu, hmu, hqu⟩ | ⟨l, hl, ρ, n, uu, n', uu', htr, hcond, hrank, hsmall⟩⟩ :=
    h2 A B i T N s V C c J' m hset y hy z hz hdom hy1
  · exact Or.inl ⟨mu, by rw [hM']; exact List.mem_append_left _ hmu, hqu⟩
  obtain ⟨n₀, u₀, n₀', u₀', hn₀, hn₀', hu₀, hu₀', hU₀, hU₀', hnew⟩ :=
    h5 A B i T N s V C c J' c' mb E l p hset hM' hball hE hEpr u hu z hz hcz hT hl hp y hy hdom f hf hbound
      p₀ hp₀ d hd hdeq
  obtain ⟨hF₀, hG₀, hbz, hcross⟩ := hnew
  have hTz : T ∈ z := hTm.1
  have hR1 := hadd z hzl _ _ _ _ hrank hF₀ hG₀ hbz hcross
  have hdiff : ∀ (n₁ u₁ : Fin ρ → B.K), (∀ a, BallRankConditions.IsImageOrCubeWitness i A.boundaryIdeal y T (n₁ a) (u₁ a)) →
      (∀ a, n₁ a ∈ monomials (pullback C.X C.π) z) → ∀ (F₀ : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K) a dd,
      coeff dd (Fin.append (fun a => MvPowerSeries.C (n₁ a)⁻¹ * compExpansion (wordExpansion l).τ p.τ (n₁ a * u₁ a)) (fun _ : Fin 1 => F₀) a -
        Fin.append (fun a => renameVars Sum.inl (MvPowerSeries.C (n₁ a)⁻¹ * (wordExpansion l).τ (n₁ a * u₁ a)))
          (fun _ : Fin 1 => F₀) a) ∈ nonUnitsIn z := by
    intro n₁ u₁ hs hm F₀ a dd
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left]
      exact coeff_compExpansion_sub_renameVars_mem_nonUnitsIn (wordExpansion l).τ p.τ p.id0 (n₁ a) (n₁ a * u₁ a)
        (inv_mul_coeff_wordExpansion_mem_nonUnitsIn hb hM hch hA h3 hset hz hT hTm hy hdom hl hpb (hs a) (hm a)) dd
    · simp only [Fin.append_right, sub_self, map_zero]
      exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  have hR2 := ratiosAlgIndependent_of_coeff_sub_mem_nonUnitsIn hb hzl _ _ _ _ hR1
    (hdiff n uu (fun a => (hsmall a).1) (fun a => (hcond a).1) _)
    (hdiff n' uu' (fun a => (hsmall a).2) (fun a => (hcond a).2.1) _)
  have hRatiosAlgIndep := ratiosAlgIndependent_renameEquiv (wordAppendVarsEquiv p l).symm _ _ hR2
  refine Or.inr ⟨l ++ [p], isPresentationWordAt_append htor hM' hl hp, ρ + 1, Fin.append n (fun _ => n₀), Fin.append uu (fun _ => u₀),
    Fin.append n' (fun _ => n₀'), Fin.append uu' (fun _ => u₀'), ?_, ?_, ?_⟩
  · rw [show ρ + 1 + m = ρ + (m + 1) by omega]; exact htr
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left, wordExpansion_append_singleton]
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hcond a
      exact ⟨h1', h2', h3', h4', hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p.id0 _ h5'), hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpansion _ _ p.id0 _ h6')⟩
    · simp only [Fin.append_right, wordExpansion_append_singleton]
      exact ⟨hn₀, hn₀', hu₀, hu₀', hasUnitCoeff_renameEquiv _ hU₀, hasUnitCoeff_renameEquiv _ hU₀'⟩
  · convert hRatiosAlgIndep using 1
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, wordExpansion_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, wordExpansion_append_singleton, renameEquiv_C_mul]
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, wordExpansion_append_singleton, renameEquiv_C_mul]
      · simp only [Fin.append_right, wordExpansion_append_singleton, renameEquiv_C_mul]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
