import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma isPoint_of_mem_of_isSeparatedVariety (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {R : Subalgebra vk.integer K}
    (hW : IsSeparatedVariety W) (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem_of_isSeparatedVariety hV hW hR)).1

lemma isOpenSubspace_self (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma subset_span {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} :
    I ⊆ span R I := fun _ hx => Submodule.subset_span hx

lemma subset_integralClosureIdeal (hI : IntegralClosureOfIdealProperties vk) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} :
    I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := fun _ hx => hI.span.2.2.1 (subset_span hx)

theorem isMember_of_le_of_isLocalSubalgebra (hB : SpecLocalizationProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R R' p}, IsSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p := by
  intro K _ _ j F V c R R' p _ _ hR' hle hm
  rcases hm with h | ⟨m, hm, i, hpi, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' (le_trans (le_of_mem_spec hR₀) (le_trans hdom.1 hle))
    exact Or.inr ⟨m, hm, i, hpi, R₁, h1, h2⟩

theorem isStrictlyStable_iff_isStable_and_forall_family (hT : TorusPresentationProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J) := by
  intro K _ _ j F V c W J _ hG
  constructor
  · rintro ⟨hJ, hk⟩
    refine ⟨⟨hJ, (hT.invIdl_iff c.isTor hG hJ).2 fun R hR => hk R hR _ (Or.inl rfl),
      fun m hm R hR p hp f hf d => ?_⟩, fun m hm R hR p hp => hk R hR p (Or.inr ⟨m, hm, hp⟩)⟩
    exact subset_integralClosureIdeal hI (hk R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)
  · rintro ⟨⟨hJ, hG', -⟩, hs⟩
    refine ⟨hJ, fun R hR p hp => ?_⟩
    rcases hp with rfl | ⟨m, hm, hp⟩
    · exact (hT.invIdl_iff c.isTor hG hJ).1 hG' R hR
    · exact hs m hm R hR p hp

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
