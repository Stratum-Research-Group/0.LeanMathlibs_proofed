import Desingularization.SemistableReduction.SncBlowups.SncBlowupNextStratum
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.LogRegularBelowStrata
open scoped BigOperators

namespace Desingularization.SemistableReduction.SingularLocusIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum

universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAtNextStratum_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hG : GradingProperties k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hModelAsFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (hCS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.InvariantOpenClosureStable k) (hMonomialIdealProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k)
    (hUS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k) (hStratumClosureProperties : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumClosureProperties k) (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum k := by
  intro A φ N E D ξ r m s hset hcod hsm hstrat hsr hD hDh hdeep
  by_cases hcase : ∃ ξ' ∈ D, ξ ≤ ξ'
  · have hone := normalizedBlowup_oneIdeal hB hV hI hN A.F.var A.F.idl
    refine ⟨oneIdeal, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_oneIdeal hSO A, fun R hR _ => by rw [hone]; exact hR, ?_⟩
    intro ξ'' hξ'' R hR hle
    rw [hone] at hR
    obtain ⟨ξ', hξ'D, hle'⟩ : ∃ ξ' ∈ D, R ≤ ξ' := by
      rcases Set.mem_insert_iff.1 hξ'' with rfl | h
      · obtain ⟨ξ', h1, h2⟩ := hcase
        exact ⟨ξ', h1, hle.trans h2⟩
      · exact ⟨ξ'', h, hle⟩
    exact isRegularWithNormalCrossings_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal hI A hR) ((hDh ξ' hξ'D).2 R hR hle')
  push Not at hcase
  have hmem : ∀ ξ', ξ' ∈ hD.toFinset.toList ↔ ξ' ∈ D := by simp
  have hr0 : 0 < r := by omega
  obtain ⟨hne, hsst, -, -, α, hcut⟩ := hStratumClosureProperties A φ N E ξ r hset.1 hstrat hr0
  have hl : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.DeeperStrataConditions A φ hD.toFinset.toList := by
    intro ξ' h
    rw [hmem] at h
    obtain ⟨⟨r', hr', hst'⟩, hsnc⟩ := hDh ξ' h
    obtain ⟨-, -, hcl, hmono, -⟩ := hStratumClosureProperties A φ N E ξ' r' hset.1 hst' hr'
    exact ⟨hst'.1, hst'.2.1, hcl, hmono, hsnc⟩
  have hξ := hstrat.1
  have hξφ := hstrat.2.1
  obtain ⟨I₂, F₂, c₂, pp₂, hS⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_partialPrincipalization hB hV hI hN hN2 hSO hMonomialIdealProperties hLR hLE hUS hLK A φ E _ ξ hset hl hξ hξφ
    fun ξ' h => hcase ξ' ((hmem ξ').1 h)
  obtain ⟨FP, cP, ppP, J, hXP, hlocP, hJ, hJ1, hJsnc, hJmono⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_isStable_ideal_snc_below_stratum hB hV hI hN hSO hLE hLF hUS hLK hLS
    A φ E _ ξ r m s hset hl hξ hξφ hcod hsm hsr hne hsst α hcut (fun ξ' r' h1 h2 => (hmem ξ').2 (hdeep ξ' r' h1 h2)) hS
  obtain ⟨Jb, hJb, hJb1, hJbgood⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_isStable_ideal_isLogRegular_below_strata hB hV hI hN hIc hG hSO hStrictlyStable hMonomialIdealProperties hCS hLF hLK A φ E _ ξ hset hl hξ hξφ hS
    hXP hlocP hJ hJ1 hJsnc hJmono
  obtain ⟨⟨I₃, hI₃, hI₃eq⟩, -⟩ := hModelAsFrame A I₂ F₂ c₂ hS.loc hS.X_eq Jb hJb
  obtain ⟨I, hIst, hover, hres, hkeep, -⟩ := hLR A I₃ hI₃
  have hW := F₂.var
  refine ⟨I, hIst, ?_, ?_⟩
  · intro R hR h1
    have hR₂ : R ∈ F₂.X := by
      rw [hS.X_eq]
      exact hS.iso R hR h1
    have h1φ : (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R := by
      rw [hI.pull_self A.F.var hset.1.phi.1.1 hR]
      exact h1
    have hR₃ : R ∈ Desingularization.LogRegularModels.normalizedBlowup F₂.X Jb := (hN.of_princ hW hJb.1.1 hR₂).2
      ⟨1, eq_spanIn_one_of_one_mem (subset_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (spanIn_eq_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (hJb1 R hR₂ h1φ)⟩
    rw [← hI₃eq] at hR₃
    exact hkeep R hR₃ (isRegularWithNormalCrossings_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.uniformizerIdeal_eq_boundaryIdeal hI A hR) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_of_isSncOffLocus hset.1 hR h1))
  · intro ξ'' hξ'' R hR hle
    obtain ⟨R₃, hR₃, hd⟩ := hover R hR
    have hR₃' : R₃ ∈ Desingularization.LogRegularModels.normalizedBlowup F₂.X Jb := by
      rw [← hI₃eq]
      exact hR₃
    have hor : ξ'' = ξ ∨ ξ'' ∈ hD.toFinset.toList := by
      rcases Set.mem_insert_iff.1 hξ'' with h | h
      · exact Or.inl h
      · exact Or.inr ((hmem _).2 h)
    exact hres R hR R₃ hR₃ hd (hJbgood R₃ hR₃' ξ'' hor (hd.1.trans hle))

end Desingularization.SemistableReduction.SingularLocusIdeals
