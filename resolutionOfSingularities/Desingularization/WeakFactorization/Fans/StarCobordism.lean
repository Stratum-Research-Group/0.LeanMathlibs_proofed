import Desingularization.WeakFactorization.Fans.StarSubdivisionSupport
import Desingularization.StatementDefinitionsSupplement
import Desingularization.WeakFactorization.Fans.SegmentSupport
import Desingularization.WeakFactorization.Fans.VerticalProjection
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem projection_sub_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : projRat (x - t • vertical) = projRat x := by
  funext j; simp [projRat, vertical, Fin.castSucc_ne_last]

theorem projection_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : projRat (x + t • vertical) = projRat x := by
  funext j; simp [projRat, vertical, Fin.castSucc_ne_last]

theorem height_sub_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : heightCoord (x - t • vertical) = heightCoord x - t := by
  simp [heightCoord, vertical]

theorem height_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : heightCoord (x + t • vertical) = heightCoord x + t := by
  simp [heightCoord, vertical]

theorem eq_of_projection_eq_of_height_eq {x y : Fin (m + 1) → ℚ} (h1 : projRat x = projRat y) (h2 : heightCoord x = heightCoord y) : x = y := by
  funext i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast j => exact congrFun h1 j

theorem mem_lowerSupport_of {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ') {x : Fin (m + 1) → ℚ}
    (hx : x ∈ S.support) (hP : ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, 0 < t → t < ε → x - t • vertical ∉ S.support) :
    x ∈ lowerBoundary S := by
  obtain ⟨y₁, hy₁, y₂, hy₂, e1, e2, h1, h2⟩ := (hc.mem_support_iff x).mp hx
  rcases h1.lt_or_eq with h1 | h1
  · obtain ⟨ε, hε, hP⟩ := hP
    set t := min (ε / 2) (heightCoord x - heightCoord y₁)
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exfalso; apply hP t ht0 htε
    refine (hc.mem_support_iff _).mpr ⟨y₁, hy₁, y₂, hy₂, by rw [projection_sub_smul_vertical, e1], by rw [projection_sub_smul_vertical, e2], ?_, ?_⟩
    · rw [height_sub_smul_vertical]; have := min_le_right (ε / 2) (heightCoord x - heightCoord y₁); linarith
    · rw [height_sub_smul_vertical]; linarith
  · rwa [← eq_of_projection_eq_of_height_eq e1 h1]

theorem mem_upperSupport_of {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ') {x : Fin (m + 1) → ℚ}
    (hx : x ∈ S.support) (hP : ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, 0 < t → t < ε → x + t • vertical ∉ S.support) :
    x ∈ upperBoundary S := by
  obtain ⟨y₁, hy₁, y₂, hy₂, e1, e2, h1, h2⟩ := (hc.mem_support_iff x).mp hx
  rcases h2.lt_or_eq with h2 | h2
  · obtain ⟨ε, hε, hP⟩ := hP
    set t := min (ε / 2) (heightCoord y₂ - heightCoord x)
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exfalso; apply hP t ht0 htε
    refine (hc.mem_support_iff _).mpr ⟨y₁, hy₁, y₂, hy₂, by rw [projection_add_smul_vertical, e1], by rw [projection_add_smul_vertical, e2], ?_, ?_⟩
    · rw [height_add_smul_vertical]; linarith
    · rw [height_add_smul_vertical]; have := min_le_right (ε / 2) (heightCoord y₂ - heightCoord x); linarith
  · rwa [← eq_of_projection_eq_of_height_eq e2 h2.symm]

theorem IsLowerBoundaryCone.face {S : SimplicialFan (m + 1)} {σ τ : Finset (Fin (m + 1) → ℤ)} (h : IsLowerBoundaryCone S σ) (hτ : τ ⊆ σ) :
    IsLowerBoundaryCone S τ := ⟨S.subset_mem σ h.1 τ hτ, fun x hx => h.2 x (by
      first
      | exact cone_mono hτ hx
      | exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hτ)) hx
      | (first
          | unfold rationalCone at hx ⊢
          | simp only [_root_.Desingularization.WeakFactorization.rationalCone] at hx ⊢
         try simp only [Set.mem_setOf_eq] at hx ⊢
         obtain ⟨c, hc0, rfl⟩ := hx
         refine ⟨fun v => if v ∈ τ then c v else 0, ?_, ?_⟩
         · first
           | (intro v _
              by_cases h' : v ∈ τ
              · simp only [if_pos h']
                first | exact hc0 v h' | exact hc0 v
              · simp only [if_neg h']
                try exact le_rfl)
           | (intro v
              by_cases h' : v ∈ τ
              · simp only [if_pos h']
                exact hc0 v
              · simp only [if_neg h']
                try exact le_rfl)
         · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ]))⟩

theorem IsUpperBoundaryCone.face {S : SimplicialFan (m + 1)} {σ τ : Finset (Fin (m + 1) → ℤ)} (h : IsUpperBoundaryCone S σ) (hτ : τ ⊆ σ) :
    IsUpperBoundaryCone S τ := ⟨S.subset_mem σ h.1 τ hτ, fun x hx => h.2 x (by
      first
      | exact cone_mono hτ hx
      | exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hτ)) hx
      | (first
          | unfold rationalCone at hx ⊢
          | simp only [_root_.Desingularization.WeakFactorization.rationalCone] at hx ⊢
         try simp only [Set.mem_setOf_eq] at hx ⊢
         obtain ⟨c, hc0, rfl⟩ := hx
         refine ⟨fun v => if v ∈ τ then c v else 0, ?_, ?_⟩
         · first
           | (intro v _
              by_cases h' : v ∈ τ
              · simp only [if_pos h']
                first | exact hc0 v h' | exact hc0 v
              · simp only [if_neg h']
                try exact le_rfl)
           | (intro v
              by_cases h' : v ∈ τ
              · simp only [if_pos h']
                exact hc0 v
              · simp only [if_neg h']
                try exact le_rfl)
         · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ]))⟩

theorem not_isProjectionIrregular_of_lower {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ') {τ : Finset (Fin (m + 1) → ℤ)}
    (h : IsLowerBoundaryCone S τ) : ¬ IsProjectionIrregular τ := by
  intro hg; apply hg
  refine ⟨hc.lower_projectionIndependent τ h, ?_⟩
  have : projImage τ ∈ Δ.cones := by
    rw [← hc.lower_image_eq]; exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨h.1, h⟩, rfl⟩
  exact Δ.unimodular _ this

theorem not_isProjectionIrregular_of_upper {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ') {τ : Finset (Fin (m + 1) → ℤ)}
    (h : IsUpperBoundaryCone S τ) : ¬ IsProjectionIrregular τ := by
  intro hg; apply hg
  refine ⟨hc.upper_projectionIndependent τ h, ?_⟩
  have : projImage τ ∈ Δ'.cones := by
    rw [← hc.upper_image_eq]; exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨h.1, h⟩, rfl⟩
  exact Δ'.unimodular _ this

section
variable {Δ Δ' : RegularFan m} {S S' : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}

theorem lower_star_iff (h : IsStarSubdivision S' S τ v) (hg : IsProjectionIrregular τ) (hc : IsToricCobordism S Δ Δ')
    (σ : Finset (Fin (m + 1) → ℤ)) : IsLowerBoundaryCone S' σ ↔ IsLowerBoundaryCone S σ := by
  have hs : S'.support = S.support := starSubdivision_support _ S S' τ v h
  obtain ⟨hτ, hne, hpr, hv, hS'⟩ := h
  constructor
  · rintro ⟨hσ, hb⟩
    rw [hs] at hb
    have hσ' := hσ
    rw [hS'] at hσ'; unfold starCones at hσ'
    rcases Finset.mem_union.mp hσ' with h1 | h1
    · exact ⟨(Finset.mem_filter.mp h1).1, hb⟩
    · exfalso
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp h1
      have hvS : toRatVec v ∈ S.support := Set.mem_biUnion hτ hv.mem_cone
      have hlow := mem_lowerSupport_of hc hvS (hb _ (cast_mem_cone_self (Finset.mem_insert_self v ρ)))
      simp only [lowerBoundary, Set.mem_iUnion] at hlow
      obtain ⟨σl, hσl, hvl⟩ := hlow
      have hsub := S.subset_of_inRelativeInterior hτ hσl.1 hv hvl
      exact not_isProjectionIrregular_of_lower hc (hσl.face hsub) hg
  · intro hl
    have hts : ¬ τ ⊆ σ := fun hts => not_isProjectionIrregular_of_lower hc (hl.face hts) hg
    refine ⟨?_, by rw [hs]; exact hl.2⟩
    rw [hS']; unfold starCones
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl.1, hts⟩)

theorem upper_star_iff (h : IsStarSubdivision S' S τ v) (hg : IsProjectionIrregular τ) (hc : IsToricCobordism S Δ Δ')
    (σ : Finset (Fin (m + 1) → ℤ)) : IsUpperBoundaryCone S' σ ↔ IsUpperBoundaryCone S σ := by
  have hs : S'.support = S.support := starSubdivision_support _ S S' τ v h
  obtain ⟨hτ, hne, hpr, hv, hS'⟩ := h
  constructor
  · rintro ⟨hσ, hb⟩
    rw [hs] at hb
    have hσ' := hσ
    rw [hS'] at hσ'; unfold starCones at hσ'
    rcases Finset.mem_union.mp hσ' with h1 | h1
    · exact ⟨(Finset.mem_filter.mp h1).1, hb⟩
    · exfalso
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp h1
      have hvS : toRatVec v ∈ S.support := Set.mem_biUnion hτ hv.mem_cone
      have hup := mem_upperSupport_of hc hvS (hb _ (cast_mem_cone_self (Finset.mem_insert_self v ρ)))
      simp only [upperBoundary, Set.mem_iUnion] at hup
      obtain ⟨σl, hσl, hvl⟩ := hup
      have hsub := S.subset_of_inRelativeInterior hτ hσl.1 hv hvl
      exact not_isProjectionIrregular_of_upper hc (hσl.face hsub) hg
  · intro hl
    have hts : ¬ τ ⊆ σ := fun hts => not_isProjectionIrregular_of_upper hc (hl.face hts) hg
    refine ⟨?_, by rw [hs]; exact hl.2⟩
    rw [hS']; unfold starCones
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl.1, hts⟩)

end

theorem starSubdivision_preserves_cobordism : StarSubdivisionPreservesCobordism := by
  intro m Δ Δ' S S' τ v h hg hc
  have hs : S'.support = S.support := starSubdivision_support _ S S' τ v h
  have hL := lower_star_iff h hg hc
  have hU := upper_star_iff h hg hc
  have eL : {σ | IsLowerBoundaryCone S' σ} = {σ | IsLowerBoundaryCone S σ} := Set.ext hL
  have eU : {σ | IsUpperBoundaryCone S' σ} = {σ | IsUpperBoundaryCone S σ} := Set.ext hU
  have fL : S'.cones.filter (IsLowerBoundaryCone S') = S.cones.filter (IsLowerBoundaryCone S) := by
    ext σ; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h'⟩ => ⟨((hL σ).mp h').1, (hL σ).mp h'⟩, fun ⟨_, h'⟩ => ⟨((hL σ).mpr h').1, (hL σ).mpr h'⟩⟩
  have fU : S'.cones.filter (IsUpperBoundaryCone S') = S.cones.filter (IsUpperBoundaryCone S) := by
    ext σ; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h'⟩ => ⟨((hU σ).mp h').1, (hU σ).mp h'⟩, fun ⟨_, h'⟩ => ⟨((hU σ).mpr h').1, (hU σ).mpr h'⟩⟩
  have sL : lowerBoundary S' = lowerBoundary S := by simp only [lowerBoundary, eL]
  have sU : upperBoundary S' = upperBoundary S := by simp only [upperBoundary, eU]
  exact
    { eq_zero_of_projRat_eq_neg := starSubdivision_preserves_convexProjection m S S' τ v h hc.eq_zero_of_projRat_eq_neg
      lower_projectionIndependent := fun σ h' => hc.lower_projectionIndependent σ ((hL σ).mp h')
      upper_projectionIndependent := fun σ h' => hc.upper_projectionIndependent σ ((hU σ).mp h')
      lower_injOn := by rw [eL]; exact hc.lower_injOn
      upper_injOn := by rw [eU]; exact hc.upper_injOn
      lower_image_eq := by rw [fL]; exact hc.lower_image_eq
      upper_image_eq := by rw [fU]; exact hc.upper_image_eq
      mem_support_iff := by intro x; rw [hs, sL, sU]; exact hc.mem_support_iff x }

end Desingularization.WeakFactorization.Fans
