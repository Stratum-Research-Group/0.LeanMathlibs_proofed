import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadicalSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_presentationsAt {V : ModelSpace vk K} (m : PresentationFamily V) {R : Subalgebra vk.integer K} (hR : R ∈ V) : ∃ p, p ∈ m.presentationsAt R := by
  obtain ⟨i, hi⟩ := m.cover R hR
  exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩

theorem presentationsAt_subset_of_mem_spec (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) {V : ModelSpace vk K} (hV : IsSeparatedVariety V) (m : PresentationFamily V)
    {R ξ : Subalgebra vk.integer K} (hR : R ∈ V) (hξ : ξ ∈ spec R) : m.presentationsAt R ⊆ m.presentationsAt ξ := by
  intro p hp
  obtain ⟨i, rfl, hi⟩ := (mem_presentationsAt_iff hB hVar hV subset_rfl m hR).mp hp
  exact ⟨i, rfl, ξ, hB.trans hi hξ, dominates_refl ξ⟩

theorem exists_wordAt_of_mem_space {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R : Subalgebra vk.integer K} (hR : R ∈ V) :
    ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (fun m _ => exists_mem_presentationsAt m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem mem_and_pairwise_comm_of_wordAt {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)}
    (hR : R ∈ V) (hl : c.IsPresentationWordAt R l) :
    (∀ p ∈ l, IsMember c R p) ∧ l.Pairwise (CommuteUpToSubstitution R) ∧ c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨?_, ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := exists_mem_of_forall₂_of_mem_right h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR p hp q hq) h2 c.comm⟩
    obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem_right h2 hq
    exact c.commT m hm R hR q hqm
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := exists_mem_of_forall₂_of_mem_left h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem exists_wordAt_containing_of_mem_chain {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R : Subalgebra vk.integer K} {p : LocalPresentation vk K}
    (hR : R ∈ V) (hp : IsMember c R p) : ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := exists_wordAt_of_mem_space c hR
    exact ⟨l, hl, (mem_and_pairwise_comm_of_wordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) q => q ∈ m.presentationsAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h; exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := exists_mem_presentationsAt m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := exists_mem_of_forall₂_of_mem_left hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem subset_of_mem_presentationsAt (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hA : CoeffSpanProperties vk) {V : ModelSpace vk K} (hV : IsSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra vk.integer K} {p p' : LocalPresentation vk K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R) (hp' : p' ∈ m.presentationsAt R)
    (I : Set K) : coeffSpan S p'.τ I ⊆ coeffSpan S p.τ I := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_changeOfParameters hB hVar hV m hR hp hp'
  exact hA.coeffSpan_subst_subset (fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2.1⟩) hf

theorem subset_of_wordAt (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hA : CoeffSpanProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}
    (hV : IsSeparatedVariety V) (c : PresentationChain F V) {R S : Subalgebra vk.integer K} {l l' : List (LocalPresentation vk K)} (hR : R ∈ V) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, MapsCoeffsInto p.τ S) (hl' : ∀ p ∈ l', MapsCoeffsInto p.τ S) (h1 : c.IsPresentationWordAt R l) (h2 : c.IsPresentationWordAt R l')
    (I : Set K) : coeffSpan S (expansionOfList l').τ I ⊆ coeffSpan S (expansionOfList l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  apply hA.coeffSpan_expansionOfList_congr
  refine List.Forall₂.cons ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (forall₂_and_of_forall_mem (forall₂_exists_of_forall₂_of_forall₂ hL1 hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, hpm, hpm'⟩
  exact ⟨hp, hp', fun J => subset_of_mem_presentationsAt hB hVar hA hV m hR hRS hpm hpm' J⟩

theorem mapsCoeffsInto_span_of_mem_presentationsAt (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hA : CoeffSpanProperties vk) {V : ModelSpace vk K} (hV : IsSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra vk.integer K} {p p' : LocalPresentation vk K} {I : Set K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R)
    (hp' : p' ∈ m.presentationsAt R) : (MapsCoeffsInto p.τ (span S I) → MapsCoeffsInto p'.τ (span S I)) ∧
    ∀ f, HasCoeffsIn (span S I) (p.τ f) → HasCoeffsIn (span S I) (p'.τ f) := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_changeOfParameters hB hVar hV m hR hp hp'
  have hnc : HasCoeffsInWithoutConstant S c := fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2.1⟩
  have h2 : ∀ f, HasCoeffsIn (span S I) (p.τ f) → HasCoeffsIn (span S I) (p'.τ f) := fun f h => by
    rw [hf]; exact hA.coefIn_subst hnc h
  exact ⟨fun hk f hfI => h2 f (hk f hfI), h2⟩

theorem mapsCoeffsInto_and_radius_mem_of_mem_chain (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {V W : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : V ⊆ W) (c : PresentationChain F V) (hInv : F.G.IsCoveredByHomogeneousCharts V)
    {R : Subalgebra vk.integer K} {p : LocalPresentation vk K} (hRV : R ∈ V) (hp : IsMember c R p) : MapsCoeffsInto p.τ R ∧ p.T ∈ R ∧ p.HasGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]; exact R.one_mem
  · exact mapsCoeffsInto_and_radius_mem_of_mem_presentationsAt hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
