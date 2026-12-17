import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

lemma le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma isPoint_of_mem_variety (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem_variety hV hW hR)).1

lemma isOpenIn_self (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma subset_spanIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ Desingularization.LogRegularModels.spanIn R I := fun _ hx => Submodule.subset_span hx

lemma subset_integralClosure (hI : IntegralClosureProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R I := fun _ hx => hI.span.2.2.1 (subset_spanIn hx)

theorem isMember_mono_of_isLocalSubalgebra (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {R R' p}, Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p := by
  intro K _ _ j F V c R R' p _ _ hR' hle hm
  rcases hm with h | ⟨m, hm, i, hpi, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' (le_trans (le_of_mem_spec hR₀) (le_trans hdom.1 hle))
    exact Or.inr ⟨m, hm, i, hpi, R₁, h1, h2⟩

theorem isStrictlyStable_iff_isStable_and_forall_families (hT : HasTorusPresentations k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.IsStrictlyStable W J) := by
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
