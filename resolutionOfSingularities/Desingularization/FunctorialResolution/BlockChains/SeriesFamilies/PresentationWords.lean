import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanOverFields
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.PresentationWords
import Desingularization.SemistableReduction.SeriesFamilies.PresentationsAt
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.FunctorialResolution.BlockChains
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.exists_isPresentationWordAt {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨L, hL⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_forall₂_of_forall_exists (r := fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (fun m _ => _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.presentationsAt_nonempty m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isMember_and_pairwise_of_isPresentationWordAt {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R : Subalgebra k K} {l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)}
    (hR : R ∈ V) (hl : c.IsPresentationWordAt R l) :
    (∀ p ∈ l, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p) ∧ _root_.Desingularization.SemistableReduction.BallPresentations.IsAdmissibleWord R c.blk l ∧ c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  have h3 := List.forall₂_drop c.blk h2
  have h4 := List.forall₂_take c.blk h2
  refine ⟨?_, ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_of_forall₂_of_mem_right h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · show (l'.drop c.blk).Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes R) ∧ (∀ p ∈ c.tor :: l'.take c.blk, ∀ q ∈ l'.drop c.blk, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q) ∧
      (0 < c.blk → ∀ p ∈ c.tor :: l'.take c.blk, _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (c.tor :: l'.take c.blk) p)
    refine ⟨_root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR p hp q hq) h3 c.comm, fun p hp q hq => ?_,
      fun hb => c.abs hb R hR _ h4⟩
    obtain ⟨m', hm', hqm'⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_of_forall₂_of_mem_right h3 hq
    rcases List.mem_cons.mp hp with rfl | hp
    · exact c.commT m' (List.mem_of_mem_drop hm') R hR q hqm'
    · obtain ⟨m, hm, hpm⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_of_forall₂_of_mem_right h4 hp
      exact c.commB m hm m' hm' R hR p hpm q hqm'
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_of_forall₂_of_mem_left h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.exists_isPresentationWordAt_mem {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R : Subalgebra k K} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K}
    (hR : R ∈ V) (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p) : ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.exists_isPresentationWordAt c hR
    exact ⟨l, hl, (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isMember_and_pairwise_of_isPresentationWordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_forall₂_of_forall_exists (r := fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) q => q ∈ m.presentationsAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h
          exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.presentationsAt_nonempty m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.exists_of_forall₂_of_mem_left hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.coeffSpan_composeList_subset (hB : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hVar : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hA : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R S : Subalgebra k K} {l l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)} (hR : R ∈ V) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ S) (hl' : ∀ p ∈ l', _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ S) (h1 : c.IsPresentationWordAt R l) (h2 : c.IsPresentationWordAt R l')
    (I : Set K) : _root_.Desingularization.SemistableReduction.BallFamilies.coeffSpan S (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ I ⊆ _root_.Desingularization.SemistableReduction.BallFamilies.coeffSpan S (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  apply _root_.Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_mono k
  refine List.Forall₂.cons ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (_root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.forall₂_and_of_forall_mem (_root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.forall₂_exists_common_of_forall₂ hL1 hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, hpm, hpm'⟩
  exact ⟨hp, hp', fun J => _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.coeffSpan_subset_of_mem_presentationsAt hB hVar hA hV m hR hRS hpm hpm' J⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_isMember (hB : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hVar : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hK : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hT : _root_.Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) {j} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hInv : F.G.IsCoveredByInvariantCharts V)
    {R : Subalgebra k K} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (hRV : R ∈ V) (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p) : _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]
    exact R.one_mem
  · exact _root_.Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_mem_presentationsAt hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.FunctorialResolution.BlockChains
