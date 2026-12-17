import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_at {V : BirationalSpace k K} (m : PresentationFamily V) {R : Subalgebra k K} (hR : R ∈ V) : ∃ p, p ∈ m.presentationsAt R := by
  obtain ⟨i, hi⟩ := m.cover R hR
  exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩

theorem at_subset_at_of_mem_spec (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ spec R) : m.presentationsAt R ⊆ m.presentationsAt ξ := by
  intro p hp
  obtain ⟨i, rfl, hi⟩ := (mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR).mp hp
  exact ⟨i, rfl, ξ, hB.trans hi hξ, dominates_refl ξ⟩

theorem exists_wordAt_of_mem {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (fun m _ => exists_mem_at m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem mem_and_wellFormed_of_wordAt {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hR : R ∈ V) (hl : c.IsPresentationWordAt R l) :
    (∀ p ∈ l, IsMember c R p) ∧ IsAdmissibleWord R c.blk l ∧ c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  have h3 := List.forall₂_drop c.blk h2
  have h4 := List.forall₂_take c.blk h2
  refine ⟨?_, ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := forall₂_exists_of_mem_right h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · show (l'.drop c.blk).Pairwise (PresentationsCommute R) ∧ (∀ p ∈ c.tor :: l'.take c.blk, ∀ q ∈ l'.drop c.blk, PresentationsCommute R p q) ∧
      (0 < c.blk → ∀ p ∈ c.tor :: l'.take c.blk, AbsorbsBySubstitution (c.tor :: l'.take c.blk) p)
    refine ⟨pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR p hp q hq) h3 c.comm, fun p hp q hq => ?_,
      fun hb => c.abs hb R hR _ h4⟩
    obtain ⟨m', hm', hqm'⟩ := forall₂_exists_of_mem_right h3 hq
    rcases List.mem_cons.mp hp with rfl | hp
    · exact c.commT m' (List.mem_of_mem_drop hm') R hR q hqm'
    · obtain ⟨m, hm, hpm⟩ := forall₂_exists_of_mem_right h4 hp
      exact c.commB m hm m' hm' R hR p hpm q hqm'
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := forall₂_exists_of_mem_left h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem exists_wordAt_containing {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} {p : LocalPresentation k K}
    (hR : R ∈ V) (hp : IsMember c R p) : ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := exists_wordAt_of_mem c hR
    exact ⟨l, hl, (mem_and_wellFormed_of_wordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) q => q ∈ m.presentationsAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h; exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := exists_mem_at m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := forall₂_exists_of_mem_left hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem coeffSpan_subset_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R) (hp' : p' ∈ m.presentationsAt R)
    (I : Set K) : coeffSpan S p'.τ I ⊆ coeffSpan S p.τ I := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  exact hA.coeffSpan_subst_subset (fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩) hf

theorem coeffSpan_wordExpansion_subset_of_isPresentationWordAt (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (hV : IsNormalSeparatedVariety V) (c : PresentationChain F V) {R S : Subalgebra k K} {l l' : List (LocalPresentation k K)} (hR : R ∈ V) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, Preserves p.τ S) (hl' : ∀ p ∈ l', Preserves p.τ S) (h1 : c.IsPresentationWordAt R l) (h2 : c.IsPresentationWordAt R l')
    (I : Set K) : coeffSpan S (wordExpansion l').τ I ⊆ coeffSpan S (wordExpansion l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  apply hA.coeffSpan_expansionOfList_congr
  refine List.Forall₂.cons ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (forall₂_and_of_forall_mem (forall₂_exists_of_forall₂_forall₂ hL1 hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, hpm, hpm'⟩
  exact ⟨hp, hp', fun J => coeffSpan_subset_of_mem_presentationsAt hB hVar hA hV m hR hRS hpm hpm' J⟩

theorem preserves_and_coefIn_of_mem_at (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} {I : Set K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R)
    (hp' : p' ∈ m.presentationsAt R) : (Preserves p.τ (spanIn S I) → Preserves p'.τ (spanIn S I)) ∧
    ∀ f, HasCoeffsIn (spanIn S I) (p.τ f) → HasCoeffsIn (spanIn S I) (p'.τ f) := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  have hnc : HasZeroConstantCoeffIn S c := fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩
  have h2 : ∀ f, HasCoeffsIn (spanIn S I) (p.τ f) → HasCoeffsIn (spanIn S I) (p'.τ f) := fun f h => by
    rw [hf]; exact hA.coefIn_subst hnc h
  exact ⟨fun hk f hfI => h2 f (hk f hfI), h2⟩

theorem preserves_and_radius_mem_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W) (c : PresentationChain F V) (hInv : F.G.IsCoveredByGradedCharts V)
    {R : Subalgebra k K} {p : LocalPresentation k K} (hRV : R ∈ V) (hp : IsMember c R p) : Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]; exact R.one_mem
  · exact preserves_and_radius_mem_of_mem_at hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
