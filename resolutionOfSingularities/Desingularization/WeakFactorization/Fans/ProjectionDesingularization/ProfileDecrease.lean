import Desingularization.WeakFactorization.Fans.MaximalConesOfStar
import Desingularization.WeakFactorization.Fans.GoodCentres
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

def StarProfileDecrease : Prop := ∀ (m : ℕ) (S S' : SimplicialFan (m + 1)) (θ : Finset (Fin (m + 1) → ℤ)) (v : Fin (m + 1) → ℤ),
  IsStarSubdivision S' S θ v →
  (∀ κ ∈ maximalCones S, θ ⊆ κ → ∀ u ∈ θ, coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧
    ∀ u' ∈ θ, coneInvariant (insert v (κ.erase u)) = coneInvariant κ → coneInvariant (insert v (κ.erase u')) = coneInvariant κ → u = u') →
  fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧
    ∀ η ∈ maximalCones S, θ ⊆ η → coneInvariant η = fanInvariant S → (∀ u ∈ θ, coneInvariant (insert v (η.erase u)) ≠ coneInvariant η) →
      fanInvariantWithCount S' < fanInvariantWithCount S

theorem toLex_le_of_forall_le {α β : Type*} [PartialOrder α] [Preorder β] (a : α) (b : β) (p : α ×ₗ β)
    (ha : ∀ x : α, a ≤ x) (hb : ∀ y : β, b ≤ y) : toLex (a, b) ≤ p := by
  rw [Prod.Lex.le_iff]
  rcases (ha (ofLex p).1).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hb _⟩

theorem toLex_zero_le (p : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) : toLex ((0 : ℕ), toLex ((0 : ℕ), toLex ((0 : ℕ), (0 : ℕ)))) ≤ p := by
  refine toLex_le_of_forall_le _ _ p (fun x => Nat.zero_le x) (fun y => ?_)
  refine toLex_le_of_forall_le _ _ y (fun x => Nat.zero_le x) (fun z => ?_)
  exact toLex_le_of_forall_le _ _ z (fun x => Nat.zero_le x) (fun x => Nat.zero_le x)

theorem maxProfile_le_of_forall {m : ℕ} {S : SimplicialFan (m + 1)} {g : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ} (h : ∀ σ ∈ maximalCones S, coneInvariant σ ≤ g) :
    fanInvariant S ≤ g := by
  unfold fanInvariant
  split_ifs with hne
  · refine Finset.max'_le _ hne g ?_
    intro y hy
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hy
    exact h σ hσ
  · exact toLex_zero_le g

private theorem coneInvariant_le_fanInvariant {m : ℕ} {S : SimplicialFan (m + 1)}
    {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ maximalCones S) : coneInvariant κ ≤ fanInvariant S := by
  have hne : (Finset.image coneInvariant (maximalCones S)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ hκ⟩
  unfold fanInvariant
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hκ)

theorem star_profile_decrease : StarProfileDecrease := by
  intro m S S' θ v hst hloc
  have hM' := maximalCones_of_isStarSubdivision hst
  have hleF : ∀ κ ∈ maximalCones S, coneInvariant κ ≤ fanInvariant S :=
    fun κ hκ => coneInvariant_le_fanInvariant hκ
  have hbound : ∀ σ ∈ maximalCones S', (σ ∈ maximalCones S ∧ ¬θ ⊆ σ) ∨
      ∃ κ ∈ maximalCones S, θ ⊆ κ ∧ ∃ u ∈ θ, insert v (κ.erase u) = σ := by
    intro σ hσ
    rw [hM'] at hσ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at hσ
    rcases hσ with h | ⟨κ, ⟨hκ, hθκ⟩, u, hu, hσ⟩
    · exact Or.inl h
    · exact Or.inr ⟨κ, hκ, hθκ, u, hu, hσ⟩
  have hF'le : fanInvariant S' ≤ fanInvariant S := by
    apply maxProfile_le_of_forall
    intro σ hσ
    rcases hbound σ hσ with ⟨h, -⟩ | ⟨κ, hκ, hθκ, u, hu, rfl⟩
    · exact hleF σ h
    · exact ((hloc κ hκ hθκ u hu).1).trans (hleF κ hκ)
  set MF := (maximalCones S).filter (fun η => coneInvariant η = fanInvariant S) with hMF
  set K := MF.filter (fun κ => θ ⊆ κ) with hK
  set A := MF.filter (fun κ => ¬θ ⊆ κ) with hA
  set E : Finset (Fin (m + 1) → ℤ) → Finset (Fin (m + 1) → ℤ) :=
    fun κ => θ.filter (fun u => coneInvariant (insert v (κ.erase u)) = coneInvariant κ) with hE
  have hsplit : K.card + A.card = MF.card := Finset.card_filter_add_card_filter_not _
  have hsub : (maximalCones S').filter (fun σ => coneInvariant σ = fanInvariant S) ⊆
      A ∪ K.biUnion (fun κ => (E κ).image (fun u => insert v (κ.erase u))) := by
    intro σ hσ
    obtain ⟨hσ, hinv⟩ := Finset.mem_filter.1 hσ
    rcases hbound σ hσ with ⟨h, hn⟩ | ⟨κ, hκ, hθκ, u, hu, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h, hinv⟩, hn⟩)
    · refine Finset.mem_union_right _ ?_
      have h1 := (hloc κ hκ hθκ u hu).1
      have hκF : coneInvariant κ = fanInvariant S :=
        le_antisymm (hleF κ hκ) (by rw [← hinv]; exact h1)
      refine Finset.mem_biUnion.2 ⟨κ, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hκ, hκF⟩, hθκ⟩, ?_⟩
      exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hinv.trans hκF.symm⟩, rfl⟩
  have hEle : ∀ κ ∈ K, (E κ).card ≤ 1 := by
    intro κ hκ
    obtain ⟨⟨hκM, -⟩, hθκ⟩ := Finset.mem_filter.1 hκ |>.imp_left Finset.mem_filter.1
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    exact (hloc κ hκM hθκ a ha).2 b hb ha' hb'
  have hcount : ((maximalCones S').filter (fun σ => coneInvariant σ = fanInvariant S)).card ≤
      A.card + ∑ κ ∈ K, (E κ).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun κ _ => Finset.card_image_le)) _))
  have hsumK : ∑ κ ∈ K, (E κ).card ≤ K.card := by
    calc ∑ κ ∈ K, (E κ).card ≤ ∑ κ ∈ K, 1 := Finset.sum_le_sum hEle
      _ = K.card := by simp
  refine ⟨?_, ?_⟩
  · rcases hF'le.lt_or_eq with hlt | heq
    · unfold fanInvariantWithCount
      exact le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt))
    · unfold fanInvariantWithCount
      rw [Prod.Lex.toLex_le_toLex]
      refine Or.inr ⟨heq, ?_⟩
      simp only [heq]
      have hMFc : MF.card = ((maximalCones S).filter
          (fun η => coneInvariant η = fanInvariant S)).card := by
        rw [hMF]
      refine le_trans hcount (le_trans (by omega : A.card + ∑ κ ∈ K, (E κ).card ≤ MF.card) ?_)
      exact le_of_eq (by rw [hMFc])
  · intro η hη hθη hηF hne
    have hηK : η ∈ K := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hη, hηF⟩, hθη⟩
    have hEη : (E η).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu => hne u hu)
    have hsumlt : ∑ κ ∈ K, (E κ).card < K.card := by
      calc ∑ κ ∈ K, (E κ).card < ∑ κ ∈ K, 1 :=
            Finset.sum_lt_sum hEle ⟨η, hηK, by rw [hEη]; exact Nat.one_pos⟩
        _ = K.card := by simp
    rcases hF'le.lt_or_eq with hlt | heq
    · unfold fanInvariantWithCount
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
    · unfold fanInvariantWithCount
      rw [Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨heq, ?_⟩
      simp only [heq]
      refine lt_of_le_of_lt hcount (lt_of_lt_of_le (by omega : A.card + ∑ κ ∈ K, (E κ).card < MF.card) ?_)
      exact le_of_eq (by rw [hMF])

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
