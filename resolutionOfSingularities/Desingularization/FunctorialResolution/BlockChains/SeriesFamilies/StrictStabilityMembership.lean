import Desingularization.SemistableReduction.SeriesFamilies.StrictStabilityMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isMember_mono_of_isLocalSubalgebra (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R R' p}, Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R' p := by
  intro K _ _ j F V c R R' p _ _ hR' hle hm
  rcases hm with h | ⟨m, hm, i, hpi, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' (le_trans (le_of_mem_spec hR₀) (le_trans hdom.1 hle))
    exact Or.inr ⟨m, hm, i, hpi, R₁, h1, h2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_iff_isStable_and_forall_families (hT : HasTorusPresentations k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W →
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c W J ↔ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c W J ∧ ∀ m ∈ c.M, m.IsStrictlyStable W J) := by
  intro K _ _ j F V c W J _ hG
  constructor
  · rintro ⟨hJ, hk⟩
    refine ⟨⟨hJ, (hT.invIdl_iff c.isTor hG hJ).2 fun R hR => hk R hR _ (Or.inl rfl),
      fun m hm R hR p hp f hf d => ?_⟩, fun m hm R hR p hp => hk R hR p (Or.inr ⟨m, hm, hp⟩)⟩
    exact subset_integralClosure hI (hk R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)
  · rintro ⟨⟨hJ, hG', -⟩, hs⟩
    refine ⟨hJ, fun R hR p hp => ?_⟩
    rcases hp with rfl | ⟨m, hm, hp⟩
    · exact (hT.invIdl_iff c.isTor hG hJ).1 hG' R hR
    · exact hs m hm R hR p hp

end Desingularization.SemistableReduction.BallFamilies.StrictStability
