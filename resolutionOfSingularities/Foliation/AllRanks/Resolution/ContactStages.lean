import Foliation.AllRanks.Resolution.ContactListOrder
import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution

namespace ContactStages

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

def contactsUpTo (j : ℕ) : List M := ((List.ofFn ci.contact).take j).reverse

lemma contactsUpTo_succ (j : ℕ) (h : j < ci.numContacts) : contactsUpTo ci (j + 1) = ci.contact ⟨j, h⟩ :: contactsUpTo ci j := by
  unfold contactsUpTo
  rw [List.take_succ]
  simp [List.getElem?_ofFn, h]

lemma length_contactsUpTo (j : ℕ) (h : j ≤ ci.numContacts) : (contactsUpTo ci j).length = j := by
  simp [contactsUpTo, h]

lemma contactsUpTo_p : contactsUpTo ci ci.numContacts = ci.contactList := by
  simp [contactsUpTo, BlowupChartData.contactList]

lemma contactsUpTo_zero : contactsUpTo ci 0 = [] := by simp [contactsUpTo]

variable (Δ : DerivationDatum M) (q : Ideal M)

lemma isContactSystem_contactsUpTo (hrun : Δ.IsContactSystem q ci.contactList) : ∀ d j, j + d = ci.numContacts → Δ.IsContactSystem q (contactsUpTo ci j)
  | 0, j, h => by rw [show j = ci.numContacts by omega, contactsUpTo_p]; exact hrun
  | d + 1, j, h => by
    have := isContactSystem_contactsUpTo hrun d (j + 1) (by omega)
    rw [contactsUpTo_succ ci j (by omega)] at this
    exact this.1

lemma invariantList_contactsUpTo : ∀ j (h : j ≤ ci.numContacts), Δ.invariantList q (contactsUpTo ci j) =
    List.ofFn (fun i : Fin j => untopOrZero (Δ.nextStageInvariant q (contactsUpTo ci i)))
  | 0, _ => by simp [contactsUpTo_zero, DerivationDatum.invariantList]
  | j + 1, h => by
    rw [contactsUpTo_succ ci j (by omega), DerivationDatum.invariantList, invariantList_contactsUpTo j (by omega), List.ofFn_succ', List.concat_eq_append]
    rfl

lemma nextStageInvariant_contactsUpTo (hrun : Δ.IsCompleteContactSystem q ci.contactList) (hv : Δ.invariantList q ci.contactList = List.ofFn ci.invariant) (j : Fin ci.numContacts) :
    Δ.nextStageInvariant q (contactsUpTo ci j) = (ci.invariant j : WithTop ℚ) := by
  have h1 := invariantList_contactsUpTo ci Δ q ci.numContacts le_rfl
  rw [contactsUpTo_p, hv] at h1
  have h2 := List.ofFn_injective h1
  have hfin : untopOrZero (Δ.nextStageInvariant q (contactsUpTo ci j)) = ci.invariant j := by
    have := congrFun h2 j
    simpa using this.symm
  have hc := isContactSystem_contactsUpTo ci Δ q hrun.1 (ci.numContacts - (j + 1)) (j + 1) (by omega)
  rw [contactsUpTo_succ ci j j.2] at hc
  rw [← hfin, ContactLists.coe_fin hc.2.1]

lemma nextStageInvariant_contactsUpTo_p (hrun : Δ.IsCompleteContactSystem q ci.contactList) : Δ.nextStageInvariant q (contactsUpTo ci ci.numContacts) = ⊤ := by rw [contactsUpTo_p]; exact hrun.2

lemma C_drop_le (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (D : DerivationDatum M) (hD : D.IsLieDatum) (hq : q.IsPrime)
    (hR : D.ideal ≤ q) : ∀ (Z : List M) (i : ℕ), D.IsContactSystem q Z → ∀ e, D.stageRees q (Z.drop i) e ≤ D.stageRees q Z e
  | [], _, _, e => by simp
  | _ :: _, 0, _, e => le_rfl
  | z :: Z, i + 1, hZ, e => by
    refine le_trans (C_drop_le h1a h1b D hD hq hR Z i hZ.1 e) ?_
    have hpos : (0 : WithTop ℚ) < D.nextStageInvariant q Z := by
      have := (h1b D q hD hq hR Z hZ.1).2.2.2.1
      exact lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) this)
    exact ((h1a D q hD hq hR Z hZ.1 _ hpos).1.2.1 e)

end ContactStages

end Foliation.AllRanks.Resolution

end
