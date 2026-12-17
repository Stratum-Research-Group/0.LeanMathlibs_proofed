import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitLogJacobian
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace ChainLiftsToEquivariant
lemma forall₂_pmap_of_forall {α β : Type*} {P : α → Prop} {Rel : α → β → Prop} (f : ∀ a, P a → β) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), (∀ a (h : P a), a ∈ l → Rel a (f a h)) → List.Forall₂ Rel l (l.pmap f H)
  | [], _, _ => List.Forall₂.nil
  | a :: l, _, h => List.Forall₂.cons (h a _ List.mem_cons_self)
      (forall₂_pmap_of_forall f l _ fun b hb hbl => h b hb (List.mem_cons_of_mem _ hbl))
end ChainLiftsToEquivariant

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

private theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

private theorem pairwise_of_forall₂_of_pairwise {α β : Type*} {P : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ P l l') (hS : l.Pairwise S)
    (hT : ∀ a b a' b', P a a' → P b b' → S a b → S' a' b') : l'.Pairwise S' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hrest ih =>
    rw [List.pairwise_cons] at hS ⊢
    refine ⟨fun b' hb' => ?_, ih hS.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_of_forall₂_of_mem_right hrest hb'
    exact hT _ _ _ _ hab hbb (hS.1 b hb)

theorem chainLiftsToEquivariant_of_chainProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k)
    (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hSubm : LogSubmersiveOfLogJacobianUnit k) : ChainLiftsToEquivariant k := by
  intro K _ _ j F V W F' V' c hW hVW hinv _hV'o hV'v hover heqv hG hyp
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt (hV'v ⟨R, hR⟩) hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hVvar : ∀ R ∈ V', IsNormalSeparatedVariety V := fun R hR => by
    obtain ⟨R₀, hR₀, _⟩ := hover R hR
    exact hV.openVar K V W (hM.var hW).1 hVW ⟨R₀, hR₀⟩
  have hex : ∀ m ∈ c.M, ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R ∈ spec (m'.A i), (m'.p i).T ∈ monomials (pullback F'.X F'.π) R := by
    intro m hm
    have hfam : ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
        ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
      rcases Set.eq_empty_or_nonempty V' with h0 | ⟨R, hR⟩
      · exact exists_presentationFamily_lift_of_eq_empty h0 m
      · refine exists_presentationFamily_lift hB hV hAlg hK (hVvar R hR) (hV'v ⟨R, hR⟩) hover m ?_
        intro R hR i hle
        exact heqv R hR (m.p i) (Or.inr ⟨m, hm, i, rfl, (exists_dominates_mem_spec_iff_le hB (hloc R hR)).2 hle⟩)
    obtain ⟨m', hAt, hp⟩ := hfam
    refine ⟨m', hAt, fun i => ?_⟩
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
      have hq : m.p l ∈ m.presentationsAt R := ⟨l, rfl, R₀, hR₀, hd⟩
      obtain ⟨-, h1, -, -⟩ := hyp R hRV' m hm (m.p l) hq
      refine ⟨hd.1 hTR0, hTne, h1.trans (radicalIn_subset_radicalIn_of_subset ?_)⟩
      rw [pullback_eq_spanIn_of_dominates hI hM hW hVW (hVvar R hRV') hR₀V (hloc R hRV') hd]
      exact spanIn_subset_radicalIn (hTrad.trans (radicalIn_subset_of_le hd.1))
  let f : ∀ m, m ∈ c.M → PresentationFamily V' := fun m hm => Classical.choose (hex m hm)
  have hf : ∀ m (hm : m ∈ c.M), (∀ R ∈ V', (f m hm).presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ((f m hm).p i).T = 0 ∨ ∀ R ∈ spec ((f m hm).A i), ((f m hm).p i).T ∈ monomials (pullback F'.X F'.π) R :=
    fun m hm => Classical.choose_spec (hex m hm)
  have hmem : ∀ m' ∈ c.M.pmap f (fun _ h => h), ∃ m ∈ c.M, ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R := by
    intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact ⟨m, hm, (hf m hm).1⟩
  have hdown : ∀ m ∈ c.M, ∀ R ∈ V', ∀ R₀ ∈ V, Dominates R R₀ → ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt R₀ := by
    intro m _ R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  have hdown' : ∀ m : PresentationFamily V, ∀ R ∈ V', ∀ R₀ ∈ V, Dominates R R₀ → ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt R₀ := by
    intro m R hR R₀ hR₀ hd q hq
    rw [← hCh.at_dom m (hVvar R hR) hR₀ (hloc R hR) hd]
    exact hq
  have hF : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) c.M
      (c.M.pmap f (fun _ h => h)) := forall₂_pmap_of_forall f c.M _ fun m hm _ => (hf m hm).1
  refine ⟨{ tor := c.tor, isTor := by rw [hG]; exact c.isTor, M := c.M.pmap f (fun _ h => h),
            πst := ?_, rad := ?_, commT := ?_, blk := c.blk, blk_le := by simpa using c.blk_le,
            comm := ?_, commB := ?_, abs := ?_, unit := ?_, rat := ?_ }, rfl, ?_⟩
  · intro m' hm' R hR p hp
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hp
    exact (hyp R hR m hm p hp).1
  · intro m' h
    obtain ⟨m, hm, rfl⟩ := List.mem_pmap.1 h
    exact (hf m hm).2
  · intro m' hm' R hR q hq
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact presentationsCommute_mono hd.1 (c.commT m hm R₀ hR₀ q (hdown m hm R hR R₀ hR₀ hd q hq))
  · exact pairwise_of_forall₂_of_pairwise (List.forall₂_drop c.blk hF) c.comm (fun m1 m2 m1' m2' h1 h2 hc => by
      intro R hR p hp q hq
      rw [h1 R hR] at hp
      rw [h2 R hR] at hq
      obtain ⟨R₀, hR₀, hd⟩ := hover R hR
      exact presentationsCommute_mono hd.1 (hc R₀ hR₀ p (hdown' m1 R hR R₀ hR₀ hd p hp) q (hdown' m2 R hR R₀ hR₀ hd q hq)))
  · intro m1' hm1' m2' hm2' R hR p hp q hq
    obtain ⟨m1, hm1, h1⟩ := exists_mem_of_forall₂_of_mem_right (List.forall₂_take c.blk hF) hm1'
    obtain ⟨m2, hm2, h2⟩ := exists_mem_of_forall₂_of_mem_right (List.forall₂_drop c.blk hF) hm2'
    rw [h1 R hR] at hp
    rw [h2 R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact presentationsCommute_mono hd.1 (c.commB m1 hm1 m2 hm2 R₀ hR₀ p (hdown' m1 R hR R₀ hR₀ hd p hp) q
      (hdown' m2 R hR R₀ hR₀ hd q hq))
  · intro hb R hR l' hl'
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    have key : ∀ (A : List (PresentationFamily V)) (B : List (PresentationFamily V')) (L : List (LocalPresentation k K)),
        List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) A B →
        List.Forall₂ (fun (m' : PresentationFamily V') p => p ∈ m'.presentationsAt R) B L →
        List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R₀) A L := by
      intro A B L hAB hBL
      induction hAB generalizing L with
      | nil => cases hBL; exact List.Forall₂.nil
      | cons hab _ ih =>
        cases hBL with
        | cons hbp hrest =>
          refine List.Forall₂.cons ?_ (ih _ hrest)
          rw [hab R hR] at hbp
          exact hdown' _ R hR R₀ hR₀ hd _ hbp
    exact c.abs hb R₀ hR₀ l' (key _ _ _ (List.forall₂_take c.blk hF) hl')
  · intro m' hm' R hR q hq hU
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨-, h1, h2, h34⟩ := hyp R hR m hm q hq
    obtain ⟨h3, h4, -⟩ := h34 hU
    exact wordExpansion_hasUnitLogJacobian_of_isUnitIn hB hV hI hM hCh hSA hK hSubm c hW hVW hinv (hVvar R hR) (hV'v ⟨R, hR⟩) heqv _ hm hR hR₀ hd hq hU
      h1 h2 h3 h4
  · intro m' hm' R hR q hq hU
    obtain ⟨m, hm, hAt⟩ := hmem m' hm'
    rw [hAt R hR] at hq
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨-, -, -, h34⟩ := hyp R hR m hm q hq
    obtain ⟨-, h4, h5⟩ := h34 hU
    have hq₀ := hdown m hm R hR R₀ hR₀ hd q hq
    have hU₀ : IsUnitIn R₀ q.T := by
      have hT : q.T ∈ R₀ := (hCh.mapsCoeffsInto_of_isMember c (hVvar R hR) hinv hR₀ (Or.inr ⟨m, hm, hq₀⟩)).2.1
      by_contra hn
      exact (hd.2 ⟨hT, hn⟩).2 hU
    exact RationalScaling.isRationalAt_of_isMonomialLocalizationOver q.τ q.id0 hd.1 (c.rat m hm R₀ hR₀ q hq₀ hU₀) (h5 R₀ hR₀ hd)
      fun x hx => ⟨hx.1, hx.2.1, h4.trans (radicalIn_subset_radicalIn_of_subset hx.2.2)⟩
  · exact forall₂_pmap_of_forall f c.M _ fun m hm _ => (hf m hm).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
