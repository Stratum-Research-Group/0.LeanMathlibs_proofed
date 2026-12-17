import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.CircuitExchangeProperty
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.CircuitRelations
import Desingularization.WeakFactorization.Fans.MaximalConesOfStar
import Desingularization.WeakFactorization.Fans.StarSubdivisionSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem isCodefinite_of_subset {η τ τ' : Finset (Fin (m + 1) → ℤ)} (h : IsCodefinite η τ') (hτ : τ ⊆ τ') (hi : ProjectionIndependent τ) :
    IsCodefinite η τ := by
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨hτ.trans h1, hi, ?_⟩
  rintro r hr ⟨⟨u, hu, hpos⟩, ⟨w, hw, hneg⟩⟩
  exact h3 r hr ⟨⟨u, hτ hu, hpos⟩, ⟨w, hτ hw, hneg⟩⟩

noncomputable def badCircuits (S : SimplicialFan (m + 1)) (τ : Finset (Fin (m + 1) → ℤ)) : Finset (Finset (Fin (m + 1) → ℤ)) :=
  ((maximalCones S).filter (fun η => τ ⊆ η ∧ ¬ IsCodefinite η τ)).biUnion (fun η => η.powerset.filter IsProjectedCircuit)

theorem mem_badCircuits {S : SimplicialFan (m + 1)} {τ θ : Finset (Fin (m + 1) → ℤ)} :
    θ ∈ badCircuits S τ ↔ IsProjectedCircuit θ ∧ ∃ η ∈ maximalCones S, τ ⊆ η ∧ ¬ IsCodefinite η τ ∧ θ ⊆ η := by
  unfold badCircuits
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨η, ⟨hη, hτη, hnc⟩, hθη, hc⟩
    exact ⟨hc, η, hη, hτη, hnc, hθη⟩
  · rintro ⟨hc, η, hη, hτη, hnc, hθη⟩
    exact ⟨η, ⟨hη, hτη, hnc⟩, hθη, hc⟩

theorem isCodefinite_of_badCircuits_eq_empty {S : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} (hb : badCircuits S τ = ∅) :
    ∀ η ∈ S.cones, τ ⊆ η → ¬ ProjectionIndependent η → IsCodefinite η τ := by
  intro η hη hτη hni
  obtain ⟨κ, hκ, hηκ⟩ := exists_mem_maximalCones_superset S hη
  obtain ⟨θ, hθη, hθ⟩ := exists_circuit_subset hni
  by_cases hcod : IsCodefinite κ τ
  · exact isCodefinite_mono hηκ hcod hτη
  · exfalso
    have hmem : θ ∈ badCircuits S τ := mem_badCircuits.2 ⟨hθ, κ, hκ, hτη.trans hηκ, hcod, hθη.trans hηκ⟩
    rw [hb] at hmem
    exact Finset.notMem_empty _ hmem

theorem exists_star_chain_removing_bad_circuit (h59 : CircuitExchangeProperty) {S : SimplicialFan (m + 1)} {τ η₀ θ : Finset (Fin (m + 1) → ℤ)} (hc : HasStronglyConvexProjection S)
    (h0 : η₀ ∈ maximalCones S) (hτ0 : τ ⊆ η₀) (hτi : ProjectionIndependent τ) (hcod : ¬ ProjectionIndependent η₀ → IsCodefinite η₀ τ)
    (hθ : θ ∈ badCircuits S τ) :
    ∃ S', StarSubdivisionChain S S' ∧ HasStronglyConvexProjection S' ∧ fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧ η₀ ∈ maximalCones S' ∧
      ∀ θ₁ ∈ badCircuits S' τ, coneInvariant θ₁ < coneInvariant θ ∨ (θ₁ ∈ badCircuits S τ ∧ θ₁ ≠ θ) := by
  obtain ⟨hθc, η, hη, hτη, hnc, hθη⟩ := mem_badCircuits.1 hθ
  have hηc : η ∈ S.cones := (mem_maximalCones.1 hη).1
  have h0c : η₀ ∈ S.cones := (mem_maximalCones.1 h0).1
  have hθS : θ ∈ S.cones := S.subset_mem η hηc θ hθη
  have h2 : 2 < θ.card := two_lt_card_of_circuit hc hηc hθc hθη hτη hτi hnc
  obtain ⟨S', v, hst, hle, hex⟩ := h59 m S θ hc hθS hθc h2
  have hθ0 : ¬ θ ⊆ η₀ := by
    intro hsub
    by_cases hpi : ProjectionIndependent η₀
    · exact hθc.1 (hpi.mono hsub)
    · exact hnc (isCodefinite_of_common_circuit hc hηc h0c hθc hθη hsub hτη (hcod hpi))
  have hvτ : v ∉ τ := fun hv => hst.centre_not_mem h0c hθ0 (hτ0 hv)
  have hmax := maximalCones_of_isStarSubdivision hst
  refine ⟨S', StarSubdivisionChain.step θ v hst (fun h => hθc.1 h.1) (StarSubdivisionChain.refl S'),
    starSubdivision_preserves_convexProjection m S S' θ v hst hc, hle, ?_, ?_⟩
  · rw [hmax]
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h0, hθ0⟩)
  · intro θ₁ hθ₁
    obtain ⟨hc₁, η', hη', hτη', hnc', hθ₁η'⟩ := mem_badCircuits.1 hθ₁
    rw [hmax, Finset.mem_union] at hη'
    rcases hη' with hη' | hη'
    · obtain ⟨hη'm, hθη'⟩ := Finset.mem_filter.1 hη'
      right
      refine ⟨mem_badCircuits.2 ⟨hc₁, η', hη'm, hτη', hnc', hθ₁η'⟩, ?_⟩
      rintro rfl
      exact hθη' hθ₁η'
    · obtain ⟨κ, hκ, hη'img⟩ := Finset.mem_biUnion.1 hη'
      obtain ⟨hκm, hθκ⟩ := Finset.mem_filter.1 hκ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hη'img
      rcases hex κ (mem_maximalCones.1 hκm).1 hθκ u hu θ₁ hθ₁η' hc₁ with hlt | hcodκ
      · exact Or.inl hlt
      · exfalso
        have hτsub : τ ⊆ κ.erase u := by
          intro x hx
          rcases Finset.mem_insert.1 (hτη' hx) with h | h
          · exact absurd (h ▸ hx) hvτ
          · exact h
        exact hnc' (isCodefinite_of_subset hcodκ hτsub hτi)

def BadCircuitsClearable (S : SimplicialFan (m + 1)) (τ η₀ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  ∃ S', StarSubdivisionChain S S' ∧ HasStronglyConvexProjection S' ∧ fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧ η₀ ∈ maximalCones S' ∧ badCircuits S' τ = ∅

theorem BadCircuitsClearable.of_starChain {S S₁ : SimplicialFan (m + 1)} {τ η₀ : Finset (Fin (m + 1) → ℤ)}
    (hch : StarSubdivisionChain S S₁) (hle : fanInvariantWithCount S₁ ≤ fanInvariantWithCount S) (h : BadCircuitsClearable S₁ τ η₀) : BadCircuitsClearable S τ η₀ := by
  obtain ⟨S', h1, h2, h3, h4, h5⟩ := h
  exact ⟨S', hch.trans h1, h2, h3.trans hle, h4, h5⟩

theorem badCircuitsClearable_of_profile_descent (h59 : CircuitExchangeProperty) {τ η₀ : Finset (Fin (m + 1) → ℤ)} (hτ0 : τ ⊆ η₀) (hτi : ProjectionIndependent τ)
    (hcod : ¬ ProjectionIndependent η₀ → IsCodefinite η₀ τ) (P : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) :
    ∀ (n : ℕ) (S : SimplicialFan (m + 1)), HasStronglyConvexProjection S → η₀ ∈ maximalCones S → (∀ θ ∈ badCircuits S τ, coneInvariant θ ≤ P) →
      ((badCircuits S τ).filter (fun θ => coneInvariant θ = P)).card ≤ n → BadCircuitsClearable S τ η₀ := by
  induction P using WellFoundedLT.induction with
  | _ P ihP =>
  have key : ∀ S : SimplicialFan (m + 1), HasStronglyConvexProjection S → η₀ ∈ maximalCones S →
      (∀ θ ∈ badCircuits S τ, coneInvariant θ ≤ P) →
      (badCircuits S τ).filter (fun θ => coneInvariant θ = P) = ∅ → BadCircuitsClearable S τ η₀ := by
    intro S hc h0 hP hF
    by_cases hb : badCircuits S τ = ∅
    · exact ⟨S, StarSubdivisionChain.refl S, hc, le_rfl, h0, hb⟩
    · have hne : ((badCircuits S τ).image coneInvariant).Nonempty :=
        (Finset.nonempty_iff_ne_empty.2 hb).image _
      set P' := ((badCircuits S τ).image coneInvariant).max' hne with hP'
      obtain ⟨θ, hθ, hθP'⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
      have hlt : P' < P := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [hP', ← hθP']
          exact hP θ hθ
        · intro heq
          have hmem : θ ∈ (badCircuits S τ).filter (fun θ => coneInvariant θ = P) :=
            Finset.mem_filter.2 ⟨hθ, hθP'.trans heq⟩
          rw [hF] at hmem
          exact Finset.notMem_empty _ hmem
      exact ihP P' hlt _ S hc h0
        (fun θ₁ h₁ => Finset.le_max' _ _ (Finset.mem_image_of_mem _ h₁)) le_rfl
  intro n
  induction n with
  | zero =>
    intro S hc h0 hP hn
    exact key S hc h0 hP (Finset.card_eq_zero.1 (Nat.le_zero.1 hn))
  | succ n ihn =>
    intro S hc h0 hP hn
    by_cases hF : (badCircuits S τ).filter (fun θ => coneInvariant θ = P) = ∅
    · exact key S hc h0 hP hF
    · obtain ⟨θ, hθF⟩ := Finset.nonempty_iff_ne_empty.2 hF
      obtain ⟨hθ, hθP⟩ := Finset.mem_filter.1 hθF
      obtain ⟨S', hch, hc', hle, h0', hS'⟩ :=
        exists_star_chain_removing_bad_circuit h59 hc h0 hτ0 hτi hcod hθ
      refine BadCircuitsClearable.of_starChain hch hle (ihn S' hc' h0' ?_ ?_)
      · intro θ₁ h₁
        rcases hS' θ₁ h₁ with hlt | ⟨hm, -⟩
        · rw [hθP] at hlt
          exact hlt.le
        · exact hP θ₁ hm
      · have hsub : (badCircuits S' τ).filter (fun θ => coneInvariant θ = P) ⊆
            ((badCircuits S τ).filter (fun θ => coneInvariant θ = P)).erase θ := by
          intro θ₁ h₁
          obtain ⟨hb₁, he₁⟩ := Finset.mem_filter.1 h₁
          rcases hS' θ₁ hb₁ with hlt | ⟨hm, hne⟩
          · rw [he₁, hθP] at hlt
            exact absurd hlt (lt_irrefl _)
          · exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hm, he₁⟩⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hθF] at hcard
        omega

theorem isCodefinite_step_of_circuit_exchange (h : CircuitExchangeProperty) : CodefiniteStep := by
  intro m S τ η₀ hc h0 hτ0 hτi hcod
  obtain ⟨P, hP⟩ := Finset.exists_le ((badCircuits S τ).image coneInvariant)
  obtain ⟨S', hch, hc', hle, h0', hb⟩ := badCircuitsClearable_of_profile_descent h hτ0 hτi hcod P _ S hc h0
    (fun θ hθ => hP _ (Finset.mem_image_of_mem _ hθ)) le_rfl
  exact ⟨S', hch, hc', hle, h0', isCodefinite_of_badCircuits_eq_empty hb⟩

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
