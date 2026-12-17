import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.ProfileExchange
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.PrimitiveCentre
import Desingularization.WeakFactorization.Fans.StarSubdivisionExistence
import Desingularization.WeakFactorization.Fans.MaximalConesOfStar
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem profile_star_le_of_face (hX : MultiplicityExchangeFormula) {S S' : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {θ : Finset (Fin (m + 1) → ℤ)}
    (hθ : IsProjectedCircuit θ) (h3 : 2 < θ.card) {v : Fin (m + 1) → ℤ} {r : (Fin (m + 1) → ℤ) → ℚ} {e : ℚ}
    (hst : IsStarSubdivision S' S θ v) (hr : IsProjectedRelation θ r) (hr0 : ∀ u ∉ θ, r u = 0) (hr1 : ∀ j ∈ θ, |r j| ≤ 1)
    (hneg : HasGoodNegativePart θ r) (he : 1 ≤ e) (hprv : projInt v ≠ 0)
    (hcen : e • projPrimitive v = ∑ z ∈ θ.filter (fun z => r z < 0), projPrimitive z)
    {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones) (hθκ : θ ⊆ κ) {u : Fin (m + 1) → ℤ} (hu : u ∈ θ) :
    coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧
    (coneInvariant (insert v (κ.erase u)) = coneInvariant κ →
      r u = -1 ∧ (∀ j ∈ κ, r j = -1 → j = u) ∧ ∀ j ∈ κ.erase u, 0 ≤ exchangeCoeff r e u j) := by
  have hind : RatLinearIndependent κ := S.linearIndependent κ hκ
  have hpr : ∀ w ∈ κ, projInt w ≠ 0 := fun w hw => projInt_ne_zero_of_convex hc hκ hw
  have hθne : ∀ w ∈ θ, r w ≠ 0 := relation_ne_zero_of_circuit hθ hr
  have hrfun : (fun w => if w ∈ θ then r w else 0) = r := by
    funext w
    by_cases hw : w ∈ θ
    · simp [hw]
    · simp [hw, hr0 w hw]
  have hrκ : IsProjectedRelation κ r := by
    have h := isRelation_extend_by_zero hθκ hr
    rwa [hrfun] at h
  have hr1κ : ∀ j ∈ κ, |r j| ≤ 1 := by
    intro j hj
    by_cases hjθ : j ∈ θ
    · exact hr1 j hjθ
    · simp [hr0 j hjθ]
  have hfilt : κ.filter (fun j => r j ≠ 0) = θ := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hj⟩
      by_contra hjθ
      exact hj (hr0 j hjθ)
    · intro hj
      exact ⟨hθκ hj, hθne j hj⟩
  have h3κ : 3 ≤ (κ.filter (fun j => r j ≠ 0)).card := by
    rw [hfilt]
    omega
  have hnegκ : HasGoodNegativePart κ r := by
    obtain ⟨⟨j, hj, hj1⟩, h2⟩ := hneg
    refine ⟨⟨j, hθκ hj, hj1⟩, ?_⟩
    rcases h2 with h2 | h2
    · left
      intro i hi
      by_cases hiθ : i ∈ θ
      · exact h2 i hiθ
      · rw [hr0 i hiθ]
        norm_num
    · right
      exact le_trans h2 (Finset.card_le_card (Finset.filter_subset_filter _ hθκ))
  have hcenκ : e • projPrimitive v = ∑ z ∈ κ.filter (fun z => r z < 0), projPrimitive z := by
    have hneg_eq : κ.filter (fun z => r z < 0) = θ.filter (fun z => r z < 0) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hjr⟩
        refine ⟨?_, hjr⟩
        by_contra hjθ
        rw [hr0 j hjθ] at hjr
        exact lt_irrefl _ hjr
      · rintro ⟨hj, hjr⟩
        exact ⟨hθκ hj, hjr⟩
    rw [hneg_eq]
    exact hcen
  obtain ⟨u₁, hu₁, hu₁v⟩ := Finset.exists_mem_ne (by omega : 1 < θ.card) v
  have hvκ : v ∉ κ := by
    intro hv
    have hρ : κ.erase u₁ ∈ S.cones := S.subset_mem κ hκ _ (Finset.erase_subset _ _)
    have hn : ¬ θ ⊆ κ.erase u₁ := fun h => by simpa using h hu₁
    exact hst.centre_not_mem hρ hn (Finset.mem_erase.mpr ⟨hu₁v.symm, hv⟩)
  have hindκ : RatLinearIndependent (insert v (κ.erase u)) :=
    S'.linearIndependent _ (hst.insert_erase_mem hκ hθκ hu)
  exact profile_exchange_le hX hind hpr hrκ hr1κ h3κ hnegκ hvκ hprv he hcenκ (hθκ hu) (hθne u hu) hindκ

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
