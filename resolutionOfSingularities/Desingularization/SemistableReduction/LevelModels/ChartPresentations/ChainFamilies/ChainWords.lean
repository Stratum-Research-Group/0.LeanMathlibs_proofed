import Desingularization.SemistableReduction.SeriesFamilies.PresentationWords
import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpan
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChainPresentations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup
  CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties PresentationChainWordProperties.radius_eq_and_numVars_eq PresentationChainWordProperties.presentationsAt_eq_of_dominates PresentationChainWordProperties.presentationsAt_subset_of_mem_spec PresentationChainWordProperties.mem_presentationsAt_iff PresentationChainWordProperties.presentationsAt_nonempty PresentationChainWordProperties.exists_reparametrization_of_mem_presentationsAt
  PresentationChainWordProperties.coeffSpan_subset_of_mem_presentationsAt PresentationChainWordProperties.dominates_refl PresentationChainWordProperties.dominates_trans PresentationChainWordProperties.forall₂_and_of_forall_mem PresentationChainWordProperties.exists_of_forall₂_of_mem_left PresentationChainWordProperties.exists_forall₂_of_forall_exists PresentationChainWordProperties.pairwise_of_forall₂
  PresentationChainWordProperties.exists_of_forall₂_of_mem_right PresentationChainWordProperties.forall₂_exists_common_of_forall₂ PresentationChainWordProperties.isLocalSubalgebra_of_mem PresentationChainWordProperties.preservesCoeffs_of_mem_presentationsAt PresentationChainWordProperties.preservesCoeffs_span_congr_of_mem_presentationsAt PresentationChainWordProperties.preservesCoeffs_of_isMember
  PresentationChainWordProperties.coeffSpan_composeList_subset PresentationChainWordProperties.exists_isPresentationWordAt PresentationChainWordProperties.isMember_and_pairwise_of_isPresentationWordAt PresentationChainWordProperties.exists_isPresentationWordAt_mem ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant
  IsMember IsStrictlyStable SamePresentations StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_presAt {V : Desingularization.LogRegularModels.Model k K} (m : ChartFamily V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ p, p ∈ m.presAt R := by
  obtain ⟨i, hi⟩ := m.cover R hR
  exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩

theorem presAt_subset_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (m : ChartFamily V)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) : m.presAt R ⊆ m.presAt ξ := by
  intro p hp
  obtain ⟨i, rfl, hi⟩ := (mem_presAt_iff hB hVar hV subset_rfl m hR).mp hp
  exact ⟨i, rfl, ξ, hB.trans hi hξ, dominates_refl ξ⟩

theorem exists_isWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R : Subalgebra k K}
    (hR : R ∈ V) :
    ∃ l, c.IsWordAt R l := by
  obtain ⟨L, hL⟩ :=
    exists_forall₂_of_forall_exists (r := fun (m : ChartFamily V) p => p ∈ m.presAt R) c.M (fun m _ => exists_mem_presAt m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem isChainPresentation_and_pairwise_commutes_of_isWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R : Subalgebra k K}
    {l : List (LocalPresentation k K)}
    (hR : R ∈ V) (hl : c.IsWordAt R l) :
    (∀ p ∈ l, IsChainPresentation c R p) ∧ ((1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R → l.Pairwise (Commutes R)) ∧ c.tor ∈ l ∧
    ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨?_, fun hv => ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := forall₂_exists_left_of_mem h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_,
      pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR hv p hp q hq) h2 c.comm⟩
    obtain ⟨m, hm, hqm⟩ := forall₂_exists_left_of_mem h2 hq
    exact c.commT m hm R hR hv q hqm
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := forall₂_exists_right_of_mem h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem exists_isWordAt_mem {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R : Subalgebra k K}
    {p : LocalPresentation k K}
    (hR : R ∈ V) (hp : IsChainPresentation c R p) : ∃ l, c.IsWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := exists_isWordAt c hR
    exact ⟨l, hl, (isChainPresentation_and_pairwise_commutes_of_isWordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ :=
      exists_forall₂_of_forall_exists (r := fun (m : ChartFamily V) q => q ∈ m.presAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h; exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := exists_mem_presAt m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := forall₂_exists_right_of_mem hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem coeffSpan_subset_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (m : ChartFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hvt : R ∈ m.vt) (hRS : R ≤ S)
    (hp : p ∈ m.presAt R)
    (hp' : p' ∈ m.presAt R) (I : Set K) : coeffSpan S p'.τ I ⊆ coeffSpan S p.τ I := by
  obtain ⟨-, c, hc, hf⟩ := exists_isReparametrization_of_mem_presAt hB hVar hV m hR hvt hp hp'
  exact hA.coeffSpan_subst_subset (fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩) hf

theorem coeffSpan_composeList_subset (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V : Desingularization.LogRegularModels.Model k K}
    (hV : Desingularization.LogRegularModels.IsNormalVariety V) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R S : Subalgebra k K} {l l' : List (LocalPresentation k K)}
    (hR : R ∈ V)
    (hv : (1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, PreservesCoeffs p.τ S) (hl' : ∀ p ∈ l', PreservesCoeffs p.τ S) (h1 : c.IsWordAt R l)
    (h2 : c.IsWordAt R l')
    (I : Set K) : coeffSpan S (composeList l').τ I ⊆ coeffSpan S (composeList l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  have hL1' := (List.forall₂_and_left _ _).2 ⟨fun m hm => c.vt m hm R hR hv, hL1⟩
  apply hA.coeffSpan_expansionOfList_congr
  refine List.Forall₂.cons
    ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (forall₂_and_of_forall_mem (forall₂_exists_common_left hL1' hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, ⟨hvt, hpm⟩, hpm'⟩
  exact ⟨hp, hp', fun J => coeffSpan_subset_of_mem_presAt hB hVar hA hV m hR hvt hRS hpm hpm' J⟩

theorem preservesCoeffs_spanIn_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (m : ChartFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} {I : Set K} (hR : R ∈ V) (hvt : R ∈ m.vt)
    (hRS : R ≤ S) (hp : p ∈ m.presAt R)
    (hp' : p' ∈ m.presAt R) : (PreservesCoeffs p.τ (Desingularization.LogRegularModels.spanIn S I) → PreservesCoeffs p'.τ (Desingularization.LogRegularModels.spanIn S I)) ∧
    ∀ f, HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p.τ f) → HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p'.τ f) := by
  obtain ⟨-, c, hc, hf⟩ := exists_isReparametrization_of_mem_presAt hB hVar hV m hR hvt hp hp'
  have hnc : HasZeroConstantCoeffIn S c := fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩
  have h2 : ∀ f, HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p.τ f) → HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p'.τ f) := fun f h => by
    rw [hf]; exact hA.coefIn_subst hnc h
  exact ⟨fun hk f hfI => h2 f (hk f hfI), h2⟩

theorem preservesCoeffs_of_isChainPresentation_of_isCovered (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) (hInv : F.G.IsCoveredByInvariantCharts V)
    {R : Subalgebra k K} {p : LocalPresentation k K} (hRV : R ∈ V) (hp : IsChainPresentation c R p) :
    PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]; exact R.one_mem
  · exact preservesCoeffs_of_mem_presAt hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties
