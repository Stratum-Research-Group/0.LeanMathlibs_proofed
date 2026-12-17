import Desingularization.SemistableReduction.SeriesFamilies.StrictStabilityMembership
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability

open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant IsMember IsStrictlyStable SamePresentations StrictStability.isLocalSubalgebra_of_mem_variety StrictStability.isPoint_of_mem_variety StrictStability.le_of_mem_spec StrictStability.isMember_mono_of_isLocalSubalgebra StrictStability.isOpenIn_self StrictStability.isStrictlyStable_iff_isStable_and_forall_families StrictStability.subset_integralClosure StrictStability.subset_spanIn StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability

universe u

variable {k : Type u} [Field k]

lemma le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma isPt_of_mem (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPt_of_mem hV hW hR)).1

lemma isOpenSubspace_self (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma subset_spanIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ Desingularization.LogRegularModels.spanIn R I := fun _ hx => Submodule.subset_span hx

lemma subset_icl (hI : IntegralClosureProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R I := fun _ hx => hI.span.2.2.1 (subset_spanIn hx)

theorem mem_mono (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R R' p}, Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsChainPresentation c R p → IsChainPresentation c R' p := by
  intro K _ _ j F V c R R' p _ _ hR' hle hm
  rcases hm with h | ⟨m, hm, i, hpi, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' (le_trans (le_of_mem_spec hR₀) (le_trans hdom.1 hle))
    exact Or.inr ⟨m, hm, i, hpi, R₁, h1, h2⟩

theorem sInv_iff (hT : HasTorusPresentations k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.IsStrictlyStable W J) := by
  intro K _ _ j F V c W J _ hG
  constructor
  · rintro ⟨hJ, hk⟩
    refine ⟨⟨hJ, (hT.invIdl_iff c.isTor hG hJ).2 fun R hR => hk R hR _ (Or.inl rfl),
      fun m hm R hR p hp f hf d => ?_⟩, fun m hm R hR p hp => hk R hR p (Or.inr ⟨m, hm, hp⟩)⟩
    exact subset_icl hI (hk R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)
  · rintro ⟨⟨hJ, hG', -⟩, hs⟩
    refine ⟨hJ, fun R hR p hp => ?_⟩
    rcases hp with rfl | ⟨m, hm, hp⟩
    · exact (hT.invIdl_iff c.isTor hG hJ).1 hG' R hR
    · exact hs m hm R hR p hp

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StrictStability
