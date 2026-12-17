import Desingularization.SemistableReduction.SeriesFamilies.EquivariantChainLift
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChartFamilyLifts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace ChainLiftsToEquivariantSpace
open Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
lemma forall₂_pmap_of_forall {α β : Type*} {P : α → Prop} {Rel : α → β → Prop} (f : ∀ a, P a → β) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), (∀ a (h : P a), a ∈ l → Rel a (f a h)) → List.Forall₂ Rel l (l.pmap f H)
  | [], _, _ => List.Forall₂.nil
  | a :: l, _, h => List.Forall₂.cons (h a _ List.mem_cons_self)
      (forall₂_pmap_of_forall f l _ fun b hb hbl => h b hb (List.mem_cons_of_mem _ hbl))
end ChainLiftsToEquivariantSpace

open Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant hiding isAlgebraicOn_of_le exists_chart_cover_of_fg forall₂_pmap exists_presentationFamily_lift_of_liesOver exists_presentationFamily_lift_of_eq_empty isLogSmooth_composeList_of_isUnitIn_radius
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLiftsToEquivariantSpace
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem chainLiftsToEquivariantSpace_of_carrierBaseChange (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hCh : ChainFamilyProperties k) (hSA : CoeffSpanProperties k)
    (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hSubm : LogSubmersiveOfIsUnitLogJacobian k) : ChainLiftsToEquivariantSpace k := by
  intro K _ _ j F V W F' V' c hW hVW hinv _hV'o hV'v hover heqv hG hyp
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt (hV'v ⟨R, hR⟩) hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hVvar : ∀ R ∈ V', Desingularization.LogRegularModels.IsNormalVariety V := fun R hR => by
    obtain ⟨R₀, hR₀, _⟩ := hover R hR
    exact hV.openVar K V W (hM.var hW).1 hVW ⟨R₀, hR₀⟩
  have hex : ∀ m ∈ c.M, ∃ m' : ChartFamily V', (∀ R ∈ V', m'.presAt R = m.presAt R) ∧
      (∀ i, (m'.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m'.A i), (m'.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R) ∧
      m'.vt = {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt} := by
    intro m hm
    have hfam : ∃ m' : ChartFamily V', (∀ R ∈ V', m'.presAt R = m.presAt R) ∧
        (∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (m'.A i), R ∈ V' ∧ m.A l ≤ R) ∧
        m'.vt = {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt} := by
      rcases Set.eq_empty_or_nonempty V' with h0 | ⟨R, hR⟩
      · exact exists_lift_chartFamily_of_eq_empty h0 m
      · refine exists_lift_chartFamily hB hV hAlg hK (hVvar R hR) (hV'v ⟨R, hR⟩) hover m ?_
        intro R hR i hle
        exact heqv R hR (m.p i) (Or.inr ⟨m, hm, i, rfl, (exists_dominates_iff_le hB (hloc R hR)).2 hle⟩)
    obtain ⟨m', hAt, hp, hvt⟩ := hfam
    refine ⟨m', hAt, fun i => ?_, hvt⟩
    obtain ⟨l, hpl, hspec⟩ := hp i
    rw [hpl]
    rcases c.rad m hm l with h | h
    · exact Or.inl h
    · right
      intro R hR
      obtain ⟨hRV', hle⟩ := hspec R hR
      obtain ⟨R₀, ⟨hR₀, hd⟩, _⟩ := hB.centre (hloc R hRV') hle
      have hR₀V : R₀ ∈ V := (m.chart l).2.1 hR₀
      obtain ⟨hTR0, hTne, hTrad⟩ := h R₀ hR₀
      have hq : m.p l ∈ m.presAt R := ⟨l, rfl, R₀, hR₀, hd⟩
      obtain ⟨-, h1, -, -⟩ := hyp R hRV' m hm (m.p l) hq
      refine ⟨hd.1 hTR0, hTne, h1.trans (radical_subset_of_subset ?_)⟩
      rw [pull_eq_spanIn_of_dominates hI hM hW hVW (hVvar R hRV') hR₀V (hloc R hRV') hd]
      exact spanIn_subset_rad_of_subset (hTrad.trans (radical_subset_radical_of_le hd.1))
  let f : ∀ m, m ∈ c.M → ChartFamily V' := fun m hm => Classical.choose (hex m hm)
  have hf : ∀ m (hm : m ∈ c.M), (∀ R ∈ V', (f m hm).presAt R = m.presAt R) ∧
      (∀ i, ((f m hm).p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec ((f m hm).A i), ((f m hm).p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R) ∧
      (f m hm).vt = {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt} :=
    fun m hm => Classical.choose_spec (hex m hm)
  have hmem : ∀ m' ∈ c.M.pmap f (fun _ h => h), ∃ m ∈ c.M, ∀ R ∈ V', m'.presAt R = m.presAt R := by
    intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact ⟨m, hm, (hf m hm).1⟩
  have hdown : ∀ m ∈ c.M, ∀ R ∈ V', ∀ R₀ ∈ V, Desingularization.LogRegularModels.Dominates R R₀ → ∀ q ∈ m.presAt R, q ∈ m.presAt R₀ := by
    intro m _ R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  have hvert : ∀ m ∈ c.M, ∀ R ∈ V', (1 : K) ∉ Desingularization.LogRegularModels.pullback F'.X F'.π R → ∀ R₀ ∈ V, Desingularization.LogRegularModels.Dominates R R₀ →
      (1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R₀ := by
    intro m hm R hR hv R₀ hR₀ hd h1
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    refine (hyp R hR m hm (m.p i) ⟨i, rfl, R₀, hi, hd⟩).2.2.2 hv ?_
    rw [pull_eq_spanIn_of_dominates hI hM hW hVW (hVvar R hR) hR₀ (hloc R hR) hd]
    exact Submodule.subset_span h1
  refine ⟨{ tor := c.tor, isTor := by rw [hG]; exact c.isTor, M := c.M.pmap f (fun _ h => h),
            πst := ?_, rad := ?_, commT := ?_, comm := ?_, vt := ?_ }, rfl, ?_⟩
  · intro m' hm' R hR p hp
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hp
    exact (hyp R hR m hm p hp).1
  · intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact (hf m hm).2.1
  · intro m' hm' R hR hv q hq
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact commutes_mono hd.1 (c.commT m hm R₀ hR₀ (hvert m hm R hR hv R₀ hR₀ hd) q (hdown m hm R hR R₀ hR₀ hd q hq))
  · rw [List.pairwise_pmap]
    refine c.comm.imp_of_mem ?_
    intro m1 m2 hm1 hm2 hc hm1' hm2' R hR hv p hp q hq
    rw [(hf m1 hm1').1 R hR] at hp
    rw [(hf m2 hm2').1 R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact commutes_mono hd.1 (hc R₀ hR₀ (hvert m1 hm1 R hR hv R₀ hR₀ hd) p (hdown m1 hm1 R hR R₀ hR₀ hd p hp) q (hdown m2 hm2 R hR R₀ hR₀ hd q hq))
  · intro m' h R hR hv
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    rw [(hf m hm).2.2]
    exact fun R₁ hR₁ hd => c.vt m hm R₁ hR₁ (hvert m hm R hR hv R₁ hR₁ hd)
  · exact forall₂_pmap_of_forall f c.M _ fun m hm _ => (hf m hm).1

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
