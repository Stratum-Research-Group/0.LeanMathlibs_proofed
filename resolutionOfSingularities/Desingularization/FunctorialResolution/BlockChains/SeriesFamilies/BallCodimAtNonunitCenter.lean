import Desingularization.SemistableReduction.SeriesFamilies.BallCodimAtNonunitCenter
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationWordAppend
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLEAtNonunitCenter_of_ballProperties (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hch : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (htor : HasTorusPresentations k) (hA : CoeffSpanProperties k)
    (hadd : RankInAppendTranscendental k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.RankConditionAtBallPoint k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.RankConditionTransportToCube k) (h3 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k) (h5 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallAddsIndependentPair k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.CodimLEAtNonunitCenter k := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt hyp
  obtain ⟨y, hy, hdom, f, hf, hbound, p₀, hp₀, d, hd, hdeq⟩ := hyp
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpb := hball z hz p hp
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  have hy1 := h1 A B i T N s V C c J' m hset hcod y hy
  obtain ⟨hTm, l, hl, ρ, n, uu, n', uu', htr, hcond, hrank, hsmall⟩ :=
    h2 A B i T N s V C c J' m hset y hy z hz hdom hy1
  obtain ⟨n₀, u₀, n₀', u₀', hn₀, hn₀', hu₀, hu₀', hU₀, hU₀', hnew⟩ :=
    h5 A B i T N s V C c J' c' mb E l p hset hM' hball hE hEpr u hu z hz hcz hT hl hp y hy hdom f hf hbound
      p₀ hp₀ d hd hdeq
  obtain ⟨hF₀, hG₀, hbz, hcross⟩ := hnew
  have hTz : T ∈ z := hTm.1
  have hR1 := hadd z hzl _ _ _ _ hrank hF₀ hG₀ hbz hcross
  have hdiff : ∀ (n₁ u₁ : Fin ρ → B.K), (∀ a, BallRankConditions.IsLiftedWitness i A.uniformizerIdeal y T (n₁ a) (u₁ a)) →
      (∀ a, n₁ a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z) → ∀ (F₀ : MvPowerSeries ((composeList l).σ ⊕ Fin p.N) B.K) a dd,
      coeff dd (Fin.append (fun a => MvPowerSeries.C (n₁ a)⁻¹ * compExpand (composeList l).τ p.τ (n₁ a * u₁ a)) (fun _ : Fin 1 => F₀) a -
        Fin.append (fun a => rename Sum.inl (MvPowerSeries.C (n₁ a)⁻¹ * (composeList l).τ (n₁ a * u₁ a)))
          (fun _ : Fin 1 => F₀) a) ∈ Desingularization.LogRegularModels.nonUnits z := by
    intro n₁ u₁ hs hm F₀ a dd
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left]
      exact compExpand_sub_rename_inl_mem_nonunits (composeList l).τ p.τ p.id0 (n₁ a) (n₁ a * u₁ a)
        (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.coeff_composeList_ballPresentation_mem_nonunits hb hM hch hA h3 hset hz hT hTm hy hdom hl hpb (hs a) (hm a)) dd
    · simp only [Fin.append_right, sub_self, map_zero]
      exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  have hR2 := ratiosAlgIndependentAt_of_eqModMaximalIdeal hb hzl _ _ _ _ hR1
    (hdiff n uu (fun a => (hsmall a).1) (fun a => (hcond a).1) _)
    (hdiff n' uu' (fun a => (hsmall a).2) (fun a => (hcond a).2.1) _)
  have hAlgIndepRenamed := ratiosAlgIndependentAt_renameEquiv (wordAppendVarsEquiv p l).symm _ _ hR2
  refine ⟨l ++ [p], _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.isPresentationWordAt_append htor hM' hl hp, ρ + 1, Fin.append n (fun _ => n₀), Fin.append uu (fun _ => u₀),
    Fin.append n' (fun _ => n₀'), Fin.append uu' (fun _ => u₀'), ?_, ?_, ?_⟩
  · rw [show ρ + 1 + m = ρ + (m + 1) by omega]; exact htr
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [Fin.append_left, composeList_append_singleton_expand]
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hcond a
      exact ⟨h1', h2', h3', h4', hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpand _ _ p.id0 _ h5'), hasUnitCoeff_renameEquiv _ (hasUnitCoeff_compExpand _ _ p.id0 _ h6')⟩
    · simp only [Fin.append_right, composeList_append_singleton_expand]
      exact ⟨hn₀, hn₀', hu₀, hu₀', hasUnitCoeff_renameEquiv _ hU₀, hasUnitCoeff_renameEquiv _ hU₀'⟩
  · convert hAlgIndepRenamed using 1
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, composeList_append_singleton_expand, renameEquiv_C_mul]
      · simp only [Fin.append_right, composeList_append_singleton_expand, renameEquiv_C_mul]
    · funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · simp only [Fin.append_left, composeList_append_singleton_expand, renameEquiv_C_mul]
      · simp only [Fin.append_right, composeList_append_singleton_expand, renameEquiv_C_mul]

end Desingularization.SemistableReduction.BallFamilies.BallCodimension
