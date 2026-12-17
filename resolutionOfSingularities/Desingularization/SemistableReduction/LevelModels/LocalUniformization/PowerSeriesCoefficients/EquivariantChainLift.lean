import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSmoothExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace ChainLiftsToEquivariant
lemma forall₂_pmap {α β : Type*} {P : α → Prop} {Rel : α → β → Prop} (f : ∀ a, P a → β) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), (∀ a (h : P a), a ∈ l → Rel a (f a h)) → List.Forall₂ Rel l (l.pmap f H)
  | [], _, _ => List.Forall₂.nil
  | a :: l, _, h => List.Forall₂.cons (h a _ List.mem_cons_self)
      (forall₂_pmap f l _ fun b hb hbl => h b hb (List.mem_cons_of_mem _ hbl))
end ChainLiftsToEquivariant

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem chainLiftsToEquivariant (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hM : ModelProperties vk) (hCh : ChainProperties vk) (hSA : CoeffSpanProperties vk)
    (hK : CoeffPreservationProperties vk) (hAlg : CarrierBaseChange vk) (hSubm : LogSubmersiveOfUnitLogJacobian vk)
    (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) : ChainLiftsToEquivariant vk := by
  intro K _ _ j F V W F' V' c hW hVW hinv _hV'o hV'v hover heqv hG hyp
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt (hV'v ⟨R, hR⟩) hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hVvar : ∀ R ∈ V', IsSeparatedVariety V := fun R hR => by
    obtain ⟨R₀, hR₀, _⟩ := hover R hR
    exact hV.openVar K V W (hM.var hW).1 hVW ⟨R₀, hR₀⟩
  have hex : ∀ m ∈ c.M, ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      (∀ i, ∀ R ∈ spec (m'.A i), (m'.p i).T ∈ monomials (pullback F'.X F'.π) R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
    intro m hm
    have hfam : ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
        ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
      rcases Set.eq_empty_or_nonempty V' with h0 | ⟨R, hR⟩
      · exact exists_presentationFamily_of_eq_empty h0 m
      · refine exists_presentationFamily_of_isOver hB hV hAlg hK (hVvar R hR) (hV'v ⟨R, hR⟩) hover m ?_
        intro R hR i hle
        exact heqv R hR (m.p i) (Or.inr ⟨m, hm, i, rfl, (exists_dominates_iff_le hB (hloc R hR)).2 hle⟩)
    obtain ⟨m', hAt, hp⟩ := hfam
    refine ⟨m', hAt, fun i => ?_, hp⟩
    obtain ⟨l, hpl, hspec⟩ := hp i
    rw [hpl]
    have h := c.rad m hm l
    intro R hR
    obtain ⟨hRV', hle⟩ := hspec R hR
    obtain ⟨R₀, ⟨hR₀, hd⟩, _⟩ := hB.centre (hloc R hRV') hle
    have hR₀V : R₀ ∈ V := (m.chart l).2.1 hR₀
    obtain ⟨hTR0, hTne, hTrad⟩ := h R₀ hR₀
    have hq : m.p l ∈ m.presentationsAt R := ⟨l, rfl, R₀, hR₀, hd⟩
    obtain ⟨-, h1, -, -⟩ := hyp R hRV' m hm (m.p l) hq
    refine ⟨hd.1 hTR0, hTne, h1.trans (radical_subset_of_subset_radical ?_)⟩
    rw [pullback_eq_span_of_dominates hI hM hW hVW (hVvar R hRV') hR₀V (hloc R hRV') hd]
    exact span_subset_radical (hTrad.trans (radical_subset_radical_of_le hd.1))
  let f : ∀ m, m ∈ c.M → PresentationFamily V' := fun m hm => Classical.choose (hex m hm)
  have hf : ∀ m (hm : m ∈ c.M), (∀ R ∈ V', (f m hm).presentationsAt R = m.presentationsAt R) ∧
      (∀ i, ∀ R ∈ spec ((f m hm).A i), ((f m hm).p i).T ∈ monomials (pullback F'.X F'.π) R) ∧
      ∀ i, ∃ l, (f m hm).p i = m.p l ∧ ∀ R ∈ spec ((f m hm).A i), R ∈ V' ∧ m.A l ≤ R :=
    fun m hm => Classical.choose_spec (hex m hm)
  have hmem : ∀ m' ∈ c.M.pmap f (fun _ h => h), ∃ m ∈ c.M, ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R := by
    intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact ⟨m, hm, (hf m hm).1⟩
  have hdown : ∀ m ∈ c.M, ∀ R ∈ V', ∀ R₀ ∈ V, Dominates R R₀ → ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt R₀ := by
    intro m _ R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  refine ⟨{ tor := c.tor, isTor := by rw [hG]; exact c.isTor, M := c.M.pmap f (fun _ h => h),
            πst := ?_, rad := ?_, commT := ?_, comm := ?_, unit := ?_, lev := ?_ }, rfl, ?_⟩
  · intro m' hm' R hR p hp
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hp
    exact (hyp R hR m hm p hp).1
  · intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact (hf m hm).2.1
  · intro m' hm' R hR q hq
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact commuteUpToSubstitution_mono hd.1 (c.commT m hm R₀ hR₀ q (hdown m hm R hR R₀ hR₀ hd q hq))
  · rw [List.pairwise_pmap]
    refine c.comm.imp_of_mem ?_
    intro m1 m2 hm1 hm2 hc hm1' hm2' R hR p hp q hq
    rw [(hf m1 hm1').1 R hR] at hp
    rw [(hf m2 hm2').1 R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact commuteUpToSubstitution_mono hd.1 (hc R₀ hR₀ p (hdown m1 hm1 R hR R₀ hR₀ hd p hp) q (hdown m2 hm2 R hR R₀ hR₀ hd q hq))
  · intro m' hm' R hR q hq hU
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨-, h1, h2, h34⟩ := hyp R hR m hm q hq
    obtain ⟨h3, h4⟩ := h34 hU
    exact logSmooth_expansionOfList_of_isUnitIn_radius hB hV hI hM hCh hSA hK hSubm hTermMemMonomialsAndNonUnitIff c hW hVW hinv (hVvar R hR) (hV'v ⟨R, hR⟩) heqv _ hm hR hR₀ hd hq hU
      h1 h2 h3 h4
  · obtain ⟨K₀, hK₀, htor, hfam, hcompat, hcT, hcc⟩ := c.lev
    refine ⟨K₀, hK₀, htor, ?_, ?_, ?_, ?_⟩
    · intro m' h i
      obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
      obtain ⟨l, hpl, -⟩ := (hf m hm).2.2 i
      rw [hpl]; exact hfam m hm l
    · intro m' h i i' R hR
      obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
      obtain ⟨l, hpl, hsp⟩ := (hf m hm).2.2 i
      obtain ⟨l', hpl', hsp'⟩ := (hf m hm).2.2 i'
      obtain ⟨hRV', hle⟩ := hsp R hR.1
      obtain ⟨-, hle'⟩ := hsp' R hR.2
      obtain ⟨R₀, ⟨hR₀, hd⟩, _⟩ := hB.centre (hloc R hRV') hle
      obtain ⟨R₁, ⟨hR₁, hd₁⟩, _⟩ := hB.centre (hloc R hRV') hle'
      obtain ⟨O, hO, hdO⟩ := hB.val_ex (hloc R hRV')
      have h01 : R₀ = R₁ := (hVvar R hRV').2 R₀ ((m.chart l).2.1 hR₀) R₁ ((m.chart l').2.1 hR₁) O hO
        ⟨hd.1.trans hdO.1, fun x hx => hdO.2 (hd.2 hx)⟩ ⟨hd₁.1.trans hdO.1, fun x hx => hdO.2 (hd₁.2 hx)⟩
      subst h01
      obtain ⟨cc, hcc1, hcc2, hcc3⟩ := hcompat m hm l l' R₀ ⟨hR₀, hR₁⟩
      rw [hpl, hpl']
      exact ⟨cc, isChangeOfParameters_mono hd.1 hcc1, hcc2, hcc3⟩
    · intro m' hm' R hR q hq
      obtain ⟨m, hm, hAt⟩ := hmem m' hm'
      rw [hAt R hR] at hq
      obtain ⟨R₀, hR₀, hd⟩ := hover R hR
      exact commuteUpToSubstitutionOverSubfield_mono_subalgebra hd.1 (hcT m hm R₀ hR₀ q (hdown m hm R hR R₀ hR₀ hd q hq))
    · rw [List.pairwise_pmap]
      refine hcc.imp_of_mem ?_
      intro m1 m2 hm1 hm2 hc hm1' hm2' R hR p hp q hq
      rw [(hf m1 hm1').1 R hR] at hp
      rw [(hf m2 hm2').1 R hR] at hq
      obtain ⟨R₀, hR₀, hd⟩ := hover R hR
      exact commuteUpToSubstitutionOverSubfield_mono_subalgebra hd.1 (hc R₀ hR₀ p (hdown m1 hm1 R hR R₀ hR₀ hd p hp) q (hdown m2 hm2 R hR R₀ hR₀ hd q hq))
  · exact forall₂_pmap f c.M _ fun m hm _ => (hf m hm).1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
