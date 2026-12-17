import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.TrivialGradingFrame
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductOfClosureIdeals
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.ClosureIdealProducts
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.StableIdealOfRelativeResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.ToricResolution
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

theorem existsBlowupWithSncLevelIdeal_of_relativeResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
    (hAll : ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) : ExistsBlowupWithSncLevelIdeal k n := by
  intro K _ _ X π hn hSt
  have hER := hAll n
  have hB : SubalgebraSpecProperties k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k)
  have hV : VarietyProperties k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k)
  have hI : IdealSheafProperties k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k)
  have hS : RegularParameterProperties k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.regularParameterProperties k)
  have hStrictlyStableIdeal : StrictlyStableIdealProperties k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strictlyStableIdealProperties k)
  have hSO : StableUnderIdealOps k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k)
  have hSI : ExistsStableIdealSncAboveRank k := existsStableIdealSncAboveRank_of_hasRelativeResolution k fun B => hAll B.effectiveDim B le_rfl
  have hLI : LogRegularAndSncLociAreOpen k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.logRegularAndSncLociAreOpen k)
  have hStrataFiniteness : StrataFiniteness k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strataFiniteness k)
  have hCD : HasCodimLEEffectiveDimAddRank k := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.hasCodimLEEffectiveDimAddRank k)
  obtain ⟨F, pp, hFX, hFπ, hAn, -, hStJ, -⟩ := principalBoundaryVarietyIsFrame k K X π n hSt hn
  subst hFX hFπ
  set A : LocalizedFrame k := ⟨K, 0, F, FunctionFieldModels.trivialChain F, pp⟩ with hA
  obtain ⟨φ, hφ, hφiff⟩ := (hLI A).2
  have hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R := fun R hR h1 => (hφiff R hR).1 h1
  have hsm : A.ResolvedForSmaller (A.effectiveDim + A.rank) 0 := fun B hB => hER B (by rcases hB with h | ⟨h, -, -⟩ <;> omega)
  obtain ⟨I₁, hI₁, hiso, hsncI⟩ := hSI A φ (A.effectiveDim + A.rank) 0 hφ hsncφ (hCD A) hsm
  obtain ⟨hI₁X, hI₁off⟩ := hStJ I₁ hI₁
  obtain ⟨hsu1, hsu2, -⟩ := normalizedBlowupPreservesPrincipalBoundary k K F.X F.π I₁ hSt.var hSt.idl (fun R hR _ => hSt.good R hR ‹_›)
    hI₁X hI₁off
  have hStY : PrincipalBoundaryVariety (normalizedBlowup F.X I₁) (pullback F.X F.π) := hsu1 (hsu2 hSt.pr)
  obtain ⟨F', pp', hF'X, hF'π, -, -, hStJ', -⟩ := principalBoundaryVarietyIsFrame k K (normalizedBlowup F.X I₁) (pullback F.X F.π) n hStY hn
  set A' : LocalizedFrame k := ⟨K, 0, F', FunctionFieldModels.trivialChain F', pp'⟩ with hA'
  have hfin : {ξ | IsStratumGenericPoint A φ ξ 1}.Finite := (hStrataFiniteness A φ hφ hsncφ).2.1.subset fun ξ h => ⟨1, h⟩
  set l := hfin.toFinset.toList with hl
  have hmem : ∀ ξ, ξ ∈ l ↔ IsStratumGenericPoint A φ ξ 1 := fun ξ => by
    rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset]; rfl
  have hnd : l.Nodup := Finset.nodup_toList _
  have hY : ∀ ξ ∈ l, ξ ∈ normalizedBlowup F.X I₁ := fun ξ h => hiso ξ ((hmem ξ).1 h).1 ((hmem ξ).1 h).2.1
  have hstr' : ∀ ξ ∈ l, IsStratumGenericPoint A' unitIdeal ξ 1 := by
    intro ξ h
    obtain ⟨hξX, -, C, hsnc, hc, hr⟩ := (hmem ξ).1 h
    refine ⟨show ξ ∈ F'.X by rw [hF'X]; exact hY ξ h, show (1 : K) ∈ (ξ : Set K) from ξ.one_mem, ?_⟩
    show ∃ C : LogCoordinates ξ (F'.π ξ), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = 1
    rw [hF'π, hI.pull_self hSt.var hSt.idl hξX]
    exact ⟨C, hsnc, hc, hr⟩
  have hσst : A'.IsStable (ResolveDeepStrataInduction.prodClosureIdeals l) :=
    ResolveDeepStrataInduction.isStable_prodClosureIdeals hSO A' l fun ξ h => StrataFiniteness.isStable_closureIdeal_of_isStratumGenericPoint_one hB hV hI hS hStrictlyStableIdeal A' (hstr' ξ h)
  obtain ⟨hσI, hσoff⟩ := hStJ' _ hσst
  obtain ⟨N, hN⟩ := ClosureIdealProducts.exists_forall_mem_forall_ge_of_forall_mem_exists_forall_ge _ l fun ξ h => ClosureIdealProducts.exists_pow_mem_spanIn_boundaryIdeal_of_isStratumGenericPoint hB hV hI hS A ((hmem ξ).1 h)
  refine ⟨I₁, ResolveDeepStrataInduction.prodClosureIdeals l, N + 1, hI₁X, hI₁off, hStY, hσI, ?_, hσoff, ?_, Nat.succ_pos _, ?_⟩
  · intro R hR
    refine ClosureIdealProducts.isPrincipalAt_prodClosureIdeals l fun ξ h => ?_
    by_cases hRξ : R ≤ ξ
    · have hsncR : IsSimpleNormalCrossingsAt A.boundaryIdeal R := hsncI ξ 1 one_pos ((hmem ξ).1 h) R hR hRξ
      obtain ⟨C, hsnc⟩ : IsSimpleNormalCrossingsAt A'.F.π R := by show IsSimpleNormalCrossingsAt F'.π R; rw [hF'π]; exact hsncR
      obtain ⟨i, hi⟩ := StrataFiniteness.exists_closureIdeal_eq_spanIn_baseUnit hB hV hI hS A' (show R ∈ F'.X by rw [hF'X]; exact hR) C hsnc
        (hstr' ξ h) hRξ
      exact ⟨_, hi⟩
    · exact ClosureIdealProducts.isPrincipalAt_closureIdeal_of_not_le hRξ
  · intro R hR h1
    obtain ⟨ξ, hξ, hRξ⟩ := ResolveDeepStrataInduction.exists_le_of_one_not_mem_prodClosureIdeals l h1
    obtain ⟨C, -⟩ := hsncI ξ 1 one_pos ((hmem ξ).1 hξ) R hR hRξ
    exact ⟨C⟩
  · intro R hR hsnc
    have h1 : (1 : K) ∈ φ R := (hφiff R hR).2 hsnc
    refine ⟨hiso R hR h1, ?_⟩
    rw [hI.pull_self hSt.var hSt.idl hR]
    exact ClosureIdealProducts.powIdeal_prodClosureIdeals_subset_boundaryIdeal hB hV hI hS A hφ.1.1 hsncφ hR h1 (hSt.pr R hR) l hnd (fun ξ h => (hmem ξ).2 h)
      (N + 1) fun ξ h f hf => hN ξ h (N + 1) (Nat.le_succ N) f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
