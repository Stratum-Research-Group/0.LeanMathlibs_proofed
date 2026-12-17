import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.StarProfile
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.ProfileSupport
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.ProfileDecrease
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.Codefiniteness
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.CircuitExchangeProperty
import Desingularization.WeakFactorization.Fans.MultiplicityExchange
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem isRelation_of_extend_zero {θ κ : Finset (Fin (m + 1) → ℤ)} (hsub : θ ⊆ κ) {r : (Fin (m + 1) → ℤ) → ℚ}
    (hr : IsProjectedRelation θ r) (hr0 : ∀ u ∉ θ, r u = 0) : IsProjectedRelation κ r := by
  obtain ⟨⟨w, hw, hrw⟩, hsum⟩ := hr
  refine ⟨⟨w, hsub hw, hrw⟩, ?_⟩
  rw [← Finset.sum_subset hsub (fun x _ hx => by rw [hr0 x hx, zero_smul])]
  exact hsum

theorem filter_neg_eq_of_extend_zero {θ κ : Finset (Fin (m + 1) → ℤ)} (hsub : θ ⊆ κ) {r : (Fin (m + 1) → ℤ) → ℚ}
    (hr0 : ∀ u ∉ θ, r u = 0) : κ.filter (fun z => r z < 0) = θ.filter (fun z => r z < 0) := by
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hz, hneg⟩
    refine ⟨?_, hneg⟩
    by_contra hzθ
    rw [hr0 z hzθ] at hneg
    exact lt_irrefl _ hneg
  · rintro ⟨hz, hneg⟩
    exact ⟨hsub hz, hneg⟩

theorem centre_not_mem_cone {S S' : SimplicialFan (m + 1)} {θ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}
    (hst : IsStarSubdivision S' S θ v) (h3 : 2 < θ.card) {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones) : v ∉ κ := by
  intro hv
  have h1 : ({v} : Finset (Fin (m + 1) → ℤ)) ∈ S.cones :=
    S.subset_mem κ hκ {v} (Finset.singleton_subset_iff.2 hv)
  have h2 : ¬ θ ⊆ {v} := by
    intro h
    have := Finset.card_le_card h
    rw [Finset.card_singleton] at this
    omega
  exact hst.centre_not_mem h1 h2 (Finset.mem_singleton_self v)

theorem exchangeCoeff_of_eq_zero {r : (Fin (m + 1) → ℤ) → ℚ} {e : ℚ} {u j : Fin (m + 1) → ℤ} (hrj : r j = 0) :
    exchangeCoeff r e u j = 0 := by
  simp [exchangeCoeff, hrj]

theorem isCodefinite_of_exchange_nonneg {S S' : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {θ : Finset (Fin (m + 1) → ℤ)} (hθ : IsProjectedCircuit θ)
    (h3 : 2 < θ.card) {v : Fin (m + 1) → ℤ} {r : (Fin (m + 1) → ℤ) → ℚ} {e : ℚ}
    (hst : IsStarSubdivision S' S θ v) (hr : IsProjectedRelation θ r) (hr0 : ∀ u ∉ θ, r u = 0) (he : 1 ≤ e) (hprv : projInt v ≠ 0)
    (hcen : e • projPrimitive v = ∑ z ∈ θ.filter (fun z => r z < 0), projPrimitive z)
    {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones) (hθκ : θ ⊆ κ) {u : Fin (m + 1) → ℤ} (hu : u ∈ θ)
    (hcc : ∀ j ∈ κ.erase u, 0 ≤ exchangeCoeff r e u j) : IsCodefinite (insert v (κ.erase u)) (κ.erase u) := by
  have hvκ : v ∉ κ := centre_not_mem_cone hst h3 hκ
  have hrκ : IsProjectedRelation κ r := isRelation_of_extend_zero hθκ hr hr0
  have huκ : u ∈ κ := hθκ hu
  have hru : r u ≠ 0 := relation_ne_zero_of_circuit hθ hr u hu
  have hcenκ : e • projPrimitive v = ∑ z ∈ κ.filter (fun z => r z < 0), projPrimitive z := by
    rw [filter_neg_eq_of_extend_zero hθκ hr0]
    exact hcen
  have hprκ : ∀ x ∈ κ, projInt x ≠ 0 := fun x hx => projInt_ne_zero_of_convex hc hκ hx
  have hmem : insert v (κ.erase u) ∈ S'.cones := hst.insert_erase_mem hκ hθκ hu
  have hpr' : ∀ x ∈ insert v (κ.erase u), projInt x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hx
    · rw [hxv]
      exact hprv
    · exact hprκ x (Finset.mem_of_mem_erase hx)
  have hρ := exchangedRelation_isRelation hrκ hvκ he hcenκ huκ hru
  refine ⟨Finset.subset_insert _ _, projectionIndependent_erase (S.linearIndependent κ hκ) hprκ hrκ huκ hru, ?_⟩
  intro s hs
  obtain ⟨t, ht⟩ := relation_unique (S'.linearIndependent _ hmem) hpr' hρ hs.2
  have key : ∀ j ∈ κ.erase u, s j = t * exchangeCoeff r e u j := by
    intro j hj
    have hjv : j ≠ v := fun h => hvκ (by rw [← h]; exact Finset.mem_of_mem_erase hj)
    rw [ht j (Finset.mem_insert_of_mem hj)]
    simp [exchangedRelation, hjv]
  rintro ⟨⟨w₁, hw₁, hpos⟩, ⟨w₂, hw₂, hneg⟩⟩
  rw [key w₁ hw₁] at hpos
  rw [key w₂ hw₂] at hneg
  have a₁ := hcc w₁ hw₁
  have a₂ := hcc w₂ hw₂
  rcases le_or_gt t 0 with ht0 | ht0
  · exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg ht0 a₁))
  · exact absurd hneg (not_lt.2 (mul_nonneg ht0.le a₂))

theorem profile_le_of_star_at_circuit {S S' : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {θ : Finset (Fin (m + 1) → ℤ)} (hθ : IsProjectedCircuit θ)
    (h3 : 2 < θ.card) {v : Fin (m + 1) → ℤ} {r : (Fin (m + 1) → ℤ) → ℚ} {e : ℚ}
    (hst : IsStarSubdivision S' S θ v) (hr : IsProjectedRelation θ r) (hr0 : ∀ u ∉ θ, r u = 0) (hr1 : ∀ j ∈ θ, |r j| ≤ 1)
    (hneg : HasGoodNegativePart θ r) (he : 1 ≤ e) (hprv : projInt v ≠ 0)
    (hcen : e • projPrimitive v = ∑ z ∈ θ.filter (fun z => r z < 0), projPrimitive z) :
    ∀ κ ∈ maximalCones S, θ ⊆ κ → ∀ u ∈ θ, coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧
      ∀ u' ∈ θ, coneInvariant (insert v (κ.erase u)) = coneInvariant κ → coneInvariant (insert v (κ.erase u')) = coneInvariant κ → u = u' := by
  intro κ hκ hθκ u hu
  have hκS : κ ∈ S.cones := (mem_maximalCones.1 hκ).1
  have h := profile_star_le multiplicity_exchange_formula hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen hκS hθκ hu
  refine ⟨h.1, fun u' hu' heq heq' => ?_⟩
  have h' := profile_star_le multiplicity_exchange_formula hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen hκS hθκ hu'
  exact ((h.2 heq).2.1 u' (hθκ hu') (h'.2 heq').1).symm

theorem circuit_step : CircuitStep := by
  intro m S η θ hc hη hηinv hθη hθ h3
  have hηS : η ∈ S.cones := (mem_maximalCones.1 hη).1
  have hθS : θ ∈ S.cones := S.subset_mem η hηS θ hθη
  obtain ⟨S', v, r, e, hst, hr, hr0, hr1, hneg, he, hprv, hcen⟩ := exists_star_data hc hθS hθ h3
  have hdec := star_profile_decrease m S S' θ v hst
    (profile_le_of_star_at_circuit hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen)
  refine ⟨S', v, hst, hdec.1, ?_⟩
  by_cases hall : ∀ u ∈ θ, coneInvariant (insert v (η.erase u)) ≠ coneInvariant η
  · exact Or.inl (hdec.2 η hη hθη hηinv hall)
  right
  push Not at hall
  obtain ⟨u, hu, heq⟩ := hall
  have hp := profile_star_le multiplicity_exchange_formula hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen hηS hθη hu
  obtain ⟨hru1, -, hcc⟩ := hp.2 heq
  have hvη : v ∉ η := centre_not_mem_cone hst h3 hηS
  have hrη : IsProjectedRelation η r := isRelation_of_extend_zero hθη hr hr0
  have hru : r u ≠ 0 := by rw [hru1]; norm_num
  have hcenη : e • projPrimitive v = ∑ z ∈ η.filter (fun z => r z < 0), projPrimitive z := by
    rw [filter_neg_eq_of_extend_zero hθη hr0]
    exact hcen
  have hprη : ∀ x ∈ η, projInt x ≠ 0 := fun x hx => projInt_ne_zero_of_convex hc hηS hx
  have hmem : insert v (η.erase u) ∈ S'.cones := hst.insert_erase_mem hηS hθη hu
  have hpr' : ∀ x ∈ insert v (η.erase u), projInt x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hx
    · rw [hxv]
      exact hprv
    · exact hprη x (Finset.mem_of_mem_erase hx)
  have hρ := exchangedRelation_isRelation hrη hvη he hcenη (hθη hu) hru
  have hmax : insert v (η.erase u) ∈ maximalCones S' := by
    rw [maximalCones_of_isStarSubdivision hst]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨η, Finset.mem_filter.2 ⟨hη, hθη⟩, Finset.mem_image.2 ⟨u, hu, rfl⟩⟩)
  refine ⟨insert v (η.erase u), hmax, coneProfile_eq_maxProfile_of_le hmax (heq.trans hηinv) hdec.1,
    η.erase u, ?_, ?_, fun _ => isCodefinite_of_exchange_nonneg hc hθ h3 hst hr hr0 he hprv hcen hηS hθη hu hcc⟩
  · rw [maxIndependent_eq_image_erase (S'.linearIndependent _ hmem) hpr' hρ]
    refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by simp [exchangedRelation]⟩, ?_⟩
    exact Finset.erase_insert (fun h => hvη (Finset.mem_of_mem_erase h))
  · have hindη : RatLinearIndependent η := S.linearIndependent η hηS
    have h1 : maxSubsetMultiplicity (insert v (η.erase u)) = maxSubsetMultiplicity η :=
      congrArg (fun p => (ofLex p).1) heq
    rw [h1, maxWeight_eq_sup hindη hprη hrη]
    show generatorWeight η u = _
    apply le_antisymm (Finset.le_sup (hθη hu))
    apply Finset.sup_le
    intro y hy
    have hratio := generatorWeight_ratio multiplicity_exchange_formula hindη hprη hrη (hθη hu) hy hru
    rw [hru1, abs_neg, abs_one, mul_one] at hratio
    have hy1 : |r y| ≤ 1 := by
      by_cases hyθ : y ∈ θ
      · exact hr1 y hyθ
      · rw [hr0 y hyθ, abs_zero]
        norm_num
    have hle : (generatorWeight η y : ℚ) ≤ generatorWeight η u := by
      rw [hratio]
      have h0 : (0 : ℚ) ≤ generatorWeight η u := Nat.cast_nonneg _
      nlinarith [abs_nonneg (r y)]
    exact_mod_cast hle

theorem circuit_exchange_property : CircuitExchangeProperty := by
  intro m S θ hc hθS hθ h3
  obtain ⟨S', v, r, e, hst, hr, hr0, hr1, hneg, he, hprv, hcen⟩ := exists_star_data hc hθS hθ h3
  have hdec := star_profile_decrease m S S' θ v hst
    (profile_le_of_star_at_circuit hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen)
  refine ⟨S', v, hst, hdec.1, ?_⟩
  intro κ hκ hθκ u hu θ₁ hθ₁ hθ₁c
  have hvθ : v ∉ θ := centre_not_mem_cone hst h3 hθS
  have hvκ : v ∉ κ := centre_not_mem_cone hst h3 hκ
  have hru : r u ≠ 0 := relation_ne_zero_of_circuit hθ hr u hu
  have hp := profile_star_le multiplicity_exchange_formula hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen hθS
    (Finset.Subset.refl θ) hu
  by_cases heq : coneInvariant (insert v (θ.erase u)) = coneInvariant θ
  · right
    obtain ⟨-, -, hcc⟩ := hp.2 heq
    apply isCodefinite_of_exchange_nonneg hc hθ h3 hst hr hr0 he hprv hcen hκ hθκ hu
    intro j hj
    by_cases hjθ : j ∈ θ
    · exact hcc j (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1, hjθ⟩)
    · rw [exchangeCoeff_of_eq_zero (hr0 j hjθ)]
  · left
    have hprθ : ∀ x ∈ θ, projInt x ≠ 0 := fun x hx => projInt_ne_zero_of_convex hc hθS hx
    have hprκ : ∀ x ∈ κ, projInt x ≠ 0 := fun x hx => projInt_ne_zero_of_convex hc hκ hx
    have hrκ : IsProjectedRelation κ r := isRelation_of_extend_zero hθκ hr hr0
    have hcenκ : e • projPrimitive v = ∑ z ∈ κ.filter (fun z => r z < 0), projPrimitive z := by
      rw [filter_neg_eq_of_extend_zero hθκ hr0]
      exact hcen
    have hmemκ : insert v (κ.erase u) ∈ S'.cones := hst.insert_erase_mem hκ hθκ hu
    have hmemθ : insert v (θ.erase u) ∈ S'.cones := hst.insert_erase_mem hθS (Finset.Subset.refl θ) hu
    have hpr'κ : ∀ x ∈ insert v (κ.erase u), projInt x ≠ 0 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with hxv | hx
      · rw [hxv]
        exact hprv
      · exact hprκ x (Finset.mem_of_mem_erase hx)
    have hpr'θ : ∀ x ∈ insert v (θ.erase u), projInt x ≠ 0 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with hxv | hx
      · rw [hxv]
        exact hprv
      · exact hprθ x (Finset.mem_of_mem_erase hx)
    have hρκ := exchangedRelation_isRelation hrκ hvκ he hcenκ (hθκ hu) hru
    have hρθ := exchangedRelation_isRelation hr hvθ he hcen hu hru
    have hsupp := circuit_eq_relation_support (S'.linearIndependent _ hmemκ) hpr'κ hρκ hθ₁ hθ₁c
    have hsub : θ₁ ⊆ insert v (θ.erase u) := by
      intro x hx
      have hx' := hx
      rw [hsupp, Finset.mem_filter] at hx'
      obtain ⟨hxη, hxρ⟩ := hx'
      rcases Finset.mem_insert.1 hxη with hxv | hxe
      · rw [hxv]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hxe).1, ?_⟩)
        by_contra hxθ
        apply hxρ
        have hxv : x ≠ v := fun h => hvκ (by rw [← h]; exact (Finset.mem_erase.1 hxe).2)
        simp only [exchangedRelation, hxv, if_false]
        exact exchangeCoeff_of_eq_zero (hr0 x hxθ)
    have hsupp' := circuit_eq_relation_support (S'.linearIndependent _ hmemθ) hpr'θ hρθ hsub hθ₁c
    have hle1 : coneInvariant θ₁ ≤ coneInvariant (insert v (θ.erase u)) := by
      rw [hsupp']
      exact coneProfile_support_le multiplicity_exchange_formula (S'.linearIndependent _ hmemθ) hpr'θ hρθ
    exact lt_of_le_of_lt hle1 (lt_of_le_of_ne hp.1 heq)

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
