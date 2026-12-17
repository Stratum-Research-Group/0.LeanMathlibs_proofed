import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution
namespace Foliation.AllRanks.Resolution.SameActionSets end Foliation.AllRanks.Resolution.SameActionSets

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution

namespace SameActions

variable {M : Type u} [CommRing M] (Δ Δ' : DerivationDatum M)

def _root_.Foliation.AllRanks.Resolution.SameActions : Prop :=
  (∀ η, ∃ η', ∀ f, Δ'.action η' f = Δ.action η f) ∧ (∀ η', ∃ η, ∀ f, Δ.action η f = Δ'.action η' f)

def _root_.Foliation.AllRanks.Resolution.SameActionSets (G : Set (Fin Δ.rank → M)) (G' : Set (Fin Δ'.rank → M)) : Prop :=
  (∀ θ ∈ G, ∃ θ' ∈ G', ∀ f, Δ'.action θ' f = Δ.action θ f) ∧ (∀ θ' ∈ G', ∃ θ ∈ G, ∀ f, Δ.action θ f = Δ'.action θ' f)

variable {Δ Δ'}

lemma _root_.Foliation.AllRanks.Resolution.SameActionSets.words_eq {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M)} (h : SameActionSets Δ Δ' G G') (g : M) :
    ∀ m, Δ.iteratedActions G g m = Δ'.iteratedActions G' g m
  | 0 => rfl
  | m + 1 => by
    ext y
    simp only [DerivationDatum.iteratedActions, Set.mem_ofPred_eq]
    rw [words_eq h g m]
    constructor
    · rintro ⟨θ, hθ, z, hz, rfl⟩
      obtain ⟨θ', hθ', e⟩ := h.1 θ hθ
      exact ⟨θ', hθ', z, hz, (e z).symm⟩
    · rintro ⟨θ', hθ', z, hz, rfl⟩
      obtain ⟨θ, hθ, e⟩ := h.2 θ' hθ'
      exact ⟨θ, hθ, z, hz, (e z).symm⟩

lemma sameActionSets_G (h : SameActions Δ Δ') (xs : List M) : SameActionSets Δ Δ' (Δ.fieldsVanishingOn xs) (Δ'.fieldsVanishingOn xs) := by
  constructor
  · intro θ hθ
    obtain ⟨θ', e⟩ := h.1 θ
    refine ⟨θ', fun x hx => ?_, e⟩
    rw [e]; exact hθ x hx
  · intro θ' hθ'
    obtain ⟨θ, e⟩ := h.2 θ'
    refine ⟨θ, fun x hx => ?_, e⟩
    rw [e]; exact hθ' x hx

lemma _root_.Foliation.AllRanks.Resolution.SameActionSets.coeffGens_eq {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M)} (h : SameActionSets Δ Δ' G G')
    (S : Set (M × ℚ)) (ι : ℚ) : Δ.coeffGens G S ι = Δ'.coeffGens G' S ι := by
  unfold DerivationDatum.coeffGens
  simp only [SameActionSets.words_eq h]

lemma _root_.Foliation.AllRanks.Resolution.SameActionSets.orderRatios_eq {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M)} (h : SameActionSets Δ Δ' G G')
    (S : Set (M × ℚ)) (q : Ideal M) : Δ.orderRatios G S q = Δ'.orderRatios G' S q := by
  unfold DerivationDatum.orderRatios
  simp only [SameActionSets.words_eq h]

def _root_.Foliation.AllRanks.Resolution.minOrTop (X : Set ℚ) : WithTop ℚ := by
  classical
  exact if h : ∃ ρ, IsLeast X ρ then ((Classical.choose h : ℚ) : WithTop ℚ) else ⊤

lemma _root_.Foliation.AllRanks.Resolution.nextInvariant_eq_minOrTop (D : DerivationDatum M) (G : Set (Fin D.rank → M)) (S : Set (M × ℚ)) (q : Ideal M) :
    D.nextInvariant G S q = minOrTop (D.orderRatios G S q) := rfl

lemma _root_.Foliation.AllRanks.Resolution.SameActionSets.nextInvariant_eq {G : Set (Fin Δ.rank → M)} {G' : Set (Fin Δ'.rank → M)} (h : SameActionSets Δ Δ' G G')
    (S : Set (M × ℚ)) (q : Ideal M) : Δ.nextInvariant G S q = Δ'.nextInvariant G' S q := by
  rw [nextInvariant_eq_minOrTop, nextInvariant_eq_minOrTop, SameActionSets.orderRatios_eq h]

variable (hA : SameActions Δ Δ') (hR : Δ.ideal = Δ'.ideal) (q : Ideal M)
include hA hR

lemma S_eq : ∀ xs : List M, Δ.stageGens q xs = Δ'.stageGens q xs
  | [] => by simp only [DerivationDatum.stageGens, hR]
  | _ :: xs => by
    simp only [DerivationDatum.stageGens]
    rw [S_eq xs, SameActionSets.nextInvariant_eq (sameActionSets_G hA xs), SameActionSets.coeffGens_eq (sameActionSets_G hA xs)]

lemma nextStageInvariant_eq (xs : List M) : Δ.nextStageInvariant q xs = Δ'.nextStageInvariant q xs := by
  unfold DerivationDatum.nextStageInvariant
  rw [S_eq hA hR q xs, SameActionSets.nextInvariant_eq (sameActionSets_G hA xs)]

lemma a_eq : ∀ xs : List M, Δ.stageInvariant q xs = Δ'.stageInvariant q xs
  | [] => rfl
  | _ :: xs => nextStageInvariant_eq hA hR q xs

lemma Cof_eq (xs : List M) (a : WithTop ℚ) : Δ.stageCoeffRees q xs a = Δ'.stageCoeffRees q xs a := by
  unfold DerivationDatum.stageCoeffRees
  rw [S_eq hA hR q xs, SameActionSets.coeffGens_eq (sameActionSets_G hA xs)]

lemma C_eq (xs : List M) : Δ.stageRees q xs = Δ'.stageRees q xs := by
  unfold DerivationDatum.stageRees
  rw [S_eq hA hR q xs]

lemma J_eq (xs : List M) : Δ.terminalRees q xs = Δ'.terminalRees q xs := Cof_eq hA hR q xs ⊤

lemma isContactSystem_iff : ∀ xs : List M, Δ.IsContactSystem q xs ↔ Δ'.IsContactSystem q xs
  | [] => Iff.rfl
  | x :: xs => by
    simp only [DerivationDatum.IsContactSystem]
    rw [isContactSystem_iff xs, nextStageInvariant_eq hA hR q xs, Cof_eq hA hR q xs]
    have hc := sameActionSets_G hA xs
    constructor
    · rintro ⟨h1, h2, h3, θ, hθ, hx⟩
      obtain ⟨θ', hθ', e⟩ := hc.1 θ hθ
      exact ⟨h1, h2, h3, θ', hθ', by rw [e]; exact hx⟩
    · rintro ⟨h1, h2, h3, θ', hθ', hx⟩
      obtain ⟨θ, hθ, e⟩ := hc.2 θ' hθ'
      exact ⟨h1, h2, h3, θ, hθ, by rw [e]; exact hx⟩

lemma isCompleteContactSystem_eq : Δ.IsCompleteContactSystem q = Δ'.IsCompleteContactSystem q := by
  funext xs
  apply propext
  unfold DerivationDatum.IsCompleteContactSystem
  rw [isContactSystem_iff hA hR q xs, nextStageInvariant_eq hA hR q xs]

lemma invariantList_eq : ∀ xs : List M, Δ.invariantList q xs = Δ'.invariantList q xs
  | [] => rfl
  | _ :: xs => by
    simp only [DerivationDatum.invariantList]
    rw [invariantList_eq xs, nextStageInvariant_eq hA hR q xs]

omit hA hR in
lemma _root_.Foliation.AllRanks.Resolution.dite_choose_congr {α β : Type*} {P P' : α → Prop} (h : P = P') (g : α → β) (d : β)
    [Decidable (∃ x, P x)] [Decidable (∃ x, P' x)] :
    (if h : ∃ x, P x then g (Classical.choose h) else d) =
      (if h : ∃ x, P' x then g (Classical.choose h) else d) := by
  subst h; congr

theorem inv_eq : Δ.invariantAt q = Δ'.invariantAt q := by
  classical
  unfold DerivationDatum.invariantAt
  have hL : Δ.invariantList q = Δ'.invariantList q := funext (invariantList_eq hA hR q)
  simp only [hL]
  exact dite_choose_congr (isCompleteContactSystem_eq hA hR q) _ _

theorem Jq_eq : Δ.terminalReesAt q = Δ'.terminalReesAt q := by
  classical
  unfold DerivationDatum.terminalReesAt
  have hL : Δ.terminalRees q = Δ'.terminalRees q := funext (J_eq hA hR q)
  simp only [hL]
  exact dite_choose_congr (isCompleteContactSystem_eq hA hR q) _ _

end SameActions

end Foliation.AllRanks.Resolution

end
