import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResolutionAboveRankOfSncAlongStrata
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
universe u

theorem resolveDeepStrata_of_resolveDeepStrataInduction {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : ResolveDeepStrataInduction k) (hF : StrataFiniteness k)
    (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k) (hE : ExistsLocalization k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) : ResolveDeepStrata k := by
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
    · rw [h]
      exact hφ
    · rw [h]
      exact hP.st l
  have hI0 : A.IsStable ((List.ofFn E).foldr mulIdeal φ) := isStable_foldr_mulIdeal hO A hst
  have hiso0 : IsIsoOffLocus A φ ((List.ofFn E).foldr mulIdeal φ) := by
    intro R hR h1
    refine (hN.of_princ A.F.var hI0.1.1 hR).2 (isPrincipalAt_foldr_mulIdeal ?_)
    intro J hJ
    have hat := hI.at_pt (isOpenIn_self hV A.F.var) (hst J hJ).1.1 hR
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h] at hat ⊢
      exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 h1⟩
    · rw [h] at hat ⊢
      obtain ⟨C, α, -, hα, hout⟩ := hP.loc R hR h1
      by_cases hl : l ∈ Set.range α
      · obtain ⟨i, rfl⟩ := hl
        exact ⟨_, hα i⟩
      · exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 (hout l hl)⟩
  obtain ⟨F', c', pp, hX, hL⟩ := exists_frame_space_eq_normalizedBlowup hE hN hV A _ hI0
  have hk := hK A _ F' c' pp hL
  have hpre := (hk.2.2.2.2.2.2 N E φ hP hiso0).1
  have hpr : ∀ R ∈ F'.X, ∀ J ∈ φ :: List.ofFn E, IsPrincipalAt (pullback A.space J) R := by
    intro R hR
    rw [hX] at hR
    have hv := hN.var A.F.var hI0.1.1
    obtain ⟨g, hg⟩ := hv.2.2.1 R hR
    have hloc : BirationalSubalgebras.IsLocalSubalgebra R := by
      obtain ⟨B, -, hB2, -⟩ := hV.pt hv.1 hR
      exact (hB.spec_iff.1 hB2).1
    obtain ⟨R0, hR0, j, hj, hj0, -, -, -, hdom⟩ := hR
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hj' : j ∈ pullback A.space ((List.ofFn E).foldr mulIdeal φ) R :=
        Submodule.subset_span ⟨R0, hR0, hdom, hj⟩
      rw [hg] at hj'
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hj'
      exact hj0 (by rw [← ht, smul_zero])
    exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI A.F.var hloc ⟨R0, hR0, hdom⟩ g hg0 hg
  have hinv : SncAlongStrata (withFrame A F' c' pp) (pullback A.space φ) (fun l => pullback A.space (E l)) m s ∅ :=
    ⟨⟨hpre, fun R hR => ⟨hpr R hR φ List.mem_cons_self,
      fun l => hpr R hR (E l) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨l, rfl⟩))⟩⟩,
      (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, Set.finite_empty, fun _ h => h.elim⟩
  exact descend_of_isIsoOffLocus hK hM A φ _ E s hP hiso0 F' c' pp hL hX
    (strictResolutionAboveRank_of_sncAlongStrata hS hF hK hM hO hE hN hV hI _ (withFrame A F' c' pp) (pullback A.space φ) N
      (fun l => pullback A.space (E l)) m s ∅ hinv rfl)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
