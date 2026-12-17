import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem presentationsAt_nonempty {V : Desingularization.LogRegularModels.Model k K} (m : PresentationFamily V) {R : Subalgebra k K} (hR : R ∈ V) : ∃ p, p ∈ m.presentationsAt R := by
  obtain ⟨i, hi⟩ := m.cover R hR
  exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩

theorem presentationsAt_subset_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (m : PresentationFamily V)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) : m.presentationsAt R ⊆ m.presentationsAt ξ := by
  intro p hp
  obtain ⟨i, rfl, hi⟩ := (mem_presentationsAt_iff hB hVar hV subset_rfl m hR).mp hp
  exact ⟨i, rfl, ξ, hB.trans hi hξ, dominates_refl ξ⟩

theorem exists_isPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (fun m _ => presentationsAt_nonempty m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem isMember_and_pairwise_of_isPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {R : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hR : R ∈ V) (hl : c.IsPresentationWordAt R l) :
    (∀ p ∈ l, IsMember c R p) ∧ l.Pairwise (Commutes R) ∧ c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨?_, ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := exists_of_forall₂_of_mem_right h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR p hp q hq) h2 c.comm⟩
    obtain ⟨m, hm, hqm⟩ := exists_of_forall₂_of_mem_right h2 hq
    exact c.commT m hm R hR q hqm
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := exists_of_forall₂_of_mem_left h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem exists_isPresentationWordAt_mem {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {R : Subalgebra k K} {p : LocalPresentation k K}
    (hR : R ∈ V) (hp : IsMember c R p) : ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := exists_isPresentationWordAt c hR
    exact ⟨l, hl, (isMember_and_pairwise_of_isPresentationWordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) q => q ∈ m.presentationsAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h; exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := presentationsAt_nonempty m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := exists_of_forall₂_of_mem_left hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem coeffSpan_subset_of_mem_presentationsAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R) (hp' : p' ∈ m.presentationsAt R)
    (I : Set K) : coeffSpan S p'.τ I ⊆ coeffSpan S p.τ I := by
  obtain ⟨-, c, hc, hf⟩ := exists_reparametrization_of_mem_presentationsAt hB hVar hV m hR hp hp'
  exact hA.coeffSpan_subst_subset (fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩) hf

theorem coeffSpan_composeList_subset (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}
    (hV : Desingularization.LogRegularModels.IsNormalVariety V) (c : PresentationChain F V) {R S : Subalgebra k K} {l l' : List (LocalPresentation k K)} (hR : R ∈ V) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, PreservesCoeffs p.τ S) (hl' : ∀ p ∈ l', PreservesCoeffs p.τ S) (h1 : c.IsPresentationWordAt R l) (h2 : c.IsPresentationWordAt R l')
    (I : Set K) : coeffSpan S (composeList l').τ I ⊆ coeffSpan S (composeList l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  apply hA.coeffSpan_expansionOfList_congr
  refine List.Forall₂.cons ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (forall₂_and_of_forall_mem (forall₂_exists_common_of_forall₂ hL1 hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, hpm, hpm'⟩
  exact ⟨hp, hp', fun J => coeffSpan_subset_of_mem_presentationsAt hB hVar hA hV m hR hRS hpm hpm' J⟩

theorem preservesCoeffs_span_congr_of_mem_presentationsAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hA : CoeffSpanProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} {I : Set K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R)
    (hp' : p' ∈ m.presentationsAt R) : (PreservesCoeffs p.τ (Desingularization.LogRegularModels.spanIn S I) → PreservesCoeffs p'.τ (Desingularization.LogRegularModels.spanIn S I)) ∧
    ∀ f, HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p.τ f) → HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p'.τ f) := by
  obtain ⟨-, c, hc, hf⟩ := exists_reparametrization_of_mem_presentationsAt hB hVar hV m hR hp hp'
  have hnc : HasZeroConstantCoeffIn S c := fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩
  have h2 : ∀ f, HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p.τ f) → HasCoeffsIn (Desingularization.LogRegularModels.spanIn S I) (p'.τ f) := fun f h => by
    rw [hf]; exact hA.coefIn_subst hnc h
  exact ⟨fun hk f hfI => h2 f (hk f hfI), h2⟩

theorem preservesCoeffs_of_isMember (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W) (c : PresentationChain F V) (hInv : F.G.IsCoveredByInvariantCharts V)
    {R : Subalgebra k K} {p : LocalPresentation k K} (hRV : R ∈ V) (hp : IsMember c R p) : PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]; exact R.one_mem
  · exact preservesCoeffs_of_mem_presentationsAt hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
