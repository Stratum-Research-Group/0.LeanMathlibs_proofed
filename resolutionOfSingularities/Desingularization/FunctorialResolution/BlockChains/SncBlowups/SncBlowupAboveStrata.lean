import Desingularization.SemistableReduction.SncBlowups.SncBlowupAboveStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupAboveRank
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupSncAboveStrata {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k)
    (hK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (hO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : BirationalAlgebra.NormalVarietyProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata k := by
  intro A φ m s hφ hsnc hcod hsm
  obtain ⟨⟨N, E, hP⟩, -⟩ := hF A φ hφ hsnc
  have hmem : ∀ J ∈ φ :: List.ofFn E, J = φ ∨ ∃ l, J = E l := by
    intro J hJ
    rcases List.mem_cons.1 hJ with h | h
    · exact Or.inl h
    · obtain ⟨l, hl⟩ := List.mem_ofFn.1 h
      exact Or.inr ⟨l, hl.symm⟩
  have hst : ∀ J ∈ φ :: List.ofFn E, A.IsStable J := by
    intro J hJ
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h]; exact hφ
    · rw [h]; exact hP.st l
  have hI0 : A.IsStable ((List.ofFn E).foldr mulIdeal φ) := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.isStable_foldr_mulIdeal hO A hst
  have hiso0 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ ((List.ofFn E).foldr mulIdeal φ) := by
    intro R hR h1
    refine (hN.of_princ A.F.var hI0.1.1 hR).2 (isPrincipalAt_foldr_mulIdeal ?_)
    intro J hJ
    have hat := hI.at_pt (isOpenSubspace_self hV A.F.var) (hst J hJ).1.1 hR
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h] at hat ⊢; exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 h1⟩
    · rw [h] at hat ⊢
      obtain ⟨C, α, -, hα, hout⟩ := hP.loc R hR h1
      by_cases hl : l ∈ Set.range α
      · obtain ⟨i, rfl⟩ := hl; exact ⟨_, hα i⟩
      · exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 (hout l hl)⟩
  obtain ⟨F', c', pp, hX, hL⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.exists_localization_frame_normalizedBlowup hE hN hV A _ hI0
  have hk := hK A _ F' c' pp hL
  have hpre := (hk.2.2.2.2.2.2 N E φ hP hiso0).1
  have hpr : ∀ R ∈ F'.X, ∀ J ∈ φ :: List.ofFn E, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R := by
    intro R hR
    rw [hX] at hR
    have hv := hN.var A.F.var hI0.1.1
    obtain ⟨g, hg⟩ := hv.2.2.1 R hR
    have hloc : BirationalAlgebra.IsLocalSubalgebra R := by
      obtain ⟨B, -, hB2, -⟩ := hV.pt hv.1 hR
      exact (hB.spec_iff.1 hB2).1
    obtain ⟨R0, hR0, j, hj, hj0, -, -, -, hdom⟩ := hR
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hj' : j ∈ Desingularization.LogRegularModels.pullback A.space ((List.ofFn E).foldr mulIdeal φ) R :=
        Submodule.subset_span ⟨R0, hR0, hdom, hj⟩
      rw [hg] at hj'
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hj'
      exact hj0 (by rw [← ht, smul_zero])
    exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI A.F.var hloc ⟨R0, hR0, hdom⟩ g hg0 hg
  have hinv : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.IsSncAlongStrataSet (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) (fun l => Desingularization.LogRegularModels.pullback A.space (E l)) m s ∅ :=
    ⟨⟨hpre, fun R hR => ⟨hpr R hR φ List.mem_cons_self,
      fun l => hpr R hR (E l) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨l, rfl⟩))⟩⟩,
      (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, Set.finite_empty, fun _ h => h.elim⟩
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_frameLocalization hK hM A φ _ E s hP hiso0 F' c' pp hL hX
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_isSncAlongStrataSet hS hF hK hM hO hE hN hV hI _ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) N
      (fun l => Desingularization.LogRegularModels.pullback A.space (E l)) m s ∅ hinv rfl)
end Desingularization.SemistableReduction.SingularLocusIdeals
