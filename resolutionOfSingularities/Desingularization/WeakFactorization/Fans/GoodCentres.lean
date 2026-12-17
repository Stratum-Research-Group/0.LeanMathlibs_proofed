import Desingularization.WeakFactorization.Fans.PrimitiveVectors
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem lex_fst_le_of_le {p q : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ} (h : p ≤ q) : (ofLex p).1 ≤ (ofLex q).1 := by
  rcases Prod.Lex.le_iff.mp h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem lex_lt_of_fst_lt {p q : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ} (h : (ofLex p).1 < (ofLex q).1) : p < q := by
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem maxProfile_le_of_fanProfile_le {S S' : SimplicialFan (m + 1)} (h : fanInvariantWithCount S' ≤ fanInvariantWithCount S) : fanInvariant S' ≤ fanInvariant S := by
  unfold fanInvariantWithCount at h
  rcases Prod.Lex.le_iff.mp h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem fanProfile_lt_of_maxProfile_lt {S S' : SimplicialFan (m + 1)} (h : fanInvariant S' < fanInvariant S) : fanInvariantWithCount S' < fanInvariantWithCount S := by
  unfold fanInvariantWithCount
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem coneProfile_fst (η : Finset (Fin (m + 1) → ℤ)) : (ofLex (coneInvariant η)).1 = maxSubsetMultiplicity η := rfl

theorem mem_maximalCones_iff {S : SimplicialFan (m + 1)} {η : Finset (Fin (m + 1) → ℤ)} :
    η ∈ maximalCones S ↔ η ∈ S.cones ∧ ∀ η' ∈ S.cones, η ⊆ η' → η' = η := by
  simp only [maximalCones, Finset.mem_filter]

theorem exists_maximal_cone_superset {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) :
    ∃ η ∈ maximalCones S, σ ⊆ η := by
  obtain ⟨η, hη, hmax⟩ := Finset.exists_max_image (S.cones.filter (fun η => σ ⊆ η)) Finset.card
    ⟨σ, Finset.mem_filter.mpr ⟨hσ, subset_refl σ⟩⟩
  rw [Finset.mem_filter] at hη
  refine ⟨η, mem_maximalCones_iff.mpr ⟨hη.1, fun η' hη' hsub => ?_⟩, hη.2⟩
  exact (Finset.eq_of_subset_of_card_le hsub
    (hmax η' (Finset.mem_filter.mpr ⟨hη', hη.2.trans hsub⟩))).symm

theorem coneProfile_le_maxProfile {S : SimplicialFan (m + 1)} {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ maximalCones S) :
    coneInvariant η ≤ fanInvariant S := by
  have hne : ((maximalCones S).image coneInvariant).Nonempty := ⟨_, Finset.mem_image_of_mem _ hη⟩
  unfold fanInvariant
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hη)

theorem exists_cone_profile_eq_max {S : SimplicialFan (m + 1)} (hne : (maximalCones S).Nonempty) : ∃ η ∈ maximalCones S, coneInvariant η = fanInvariant S := by
  have hne' : ((maximalCones S).image coneInvariant).Nonempty := hne.image _
  obtain ⟨η, hη, he⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne')
  refine ⟨η, hη, ?_⟩
  unfold fanInvariant
  rw [dif_pos hne']
  exact he

theorem coneProfile_eq_maxProfile_of_le {S S' : SimplicialFan (m + 1)} {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ maximalCones S')
    (he : coneInvariant η = fanInvariant S) (hle : fanInvariantWithCount S' ≤ fanInvariantWithCount S) : coneInvariant η = fanInvariant S' := by
  exact le_antisymm (coneProfile_le_maxProfile hη) ((maxProfile_le_of_fanProfile_le hle).trans he.ge)

theorem projMultiplicity_le_maxWeight {σ η : Finset (Fin (m + 1) → ℤ)} (h : σ ⊆ η) : projectionMultiplicity σ ≤ maxSubsetMultiplicity η := by
  unfold maxSubsetMultiplicity
  exact Finset.le_sup (f := projectionMultiplicity) (Finset.mem_powerset.mpr h)

theorem one_lt_maxWeight {S : SimplicialFan (m + 1)} (hS : ∃ σ ∈ S.cones, ProjectionIndependent σ ∧ 1 < projectionMultiplicity σ)
    {η : Finset (Fin (m + 1) → ℤ)} (he : coneInvariant η = fanInvariant S) : 1 < maxSubsetMultiplicity η := by
  obtain ⟨σ, hσ, _, h1⟩ := hS
  obtain ⟨η₀, hη₀, hsub⟩ := exists_maximal_cone_superset hσ
  have h2 : coneInvariant η₀ ≤ coneInvariant η := (coneProfile_le_maxProfile hη₀).trans he.ge
  have h3 := lex_fst_le_of_le h2
  rw [coneProfile_fst, coneProfile_fst] at h3
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 (projMultiplicity_le_maxWeight hsub)) h3

theorem projectionIndependent_of_projMultiplicity_pos {σ : Finset (Fin (m + 1) → ℤ)} (h : 0 < projectionMultiplicity σ) : ProjectionIndependent σ := by
  by_contra hc
  unfold projectionMultiplicity at h
  rw [if_neg hc] at h
  exact lt_irrefl 0 h

theorem exists_maxIndependent_projMultiplicity_eq (hmono : MultiplicityMonotone) {η : Finset (Fin (m + 1) → ℤ)} (h : 0 < maxSubsetMultiplicity η) :
    ∃ γ ∈ maximalIndependentSubsets η, projectionMultiplicity γ = maxSubsetMultiplicity η := by
  obtain ⟨δ, hδ, hδeq⟩ := Finset.exists_mem_eq_sup η.powerset ⟨∅, Finset.empty_mem_powerset η⟩ projectionMultiplicity
  have hmsm : maxSubsetMultiplicity η = projectionMultiplicity δ := hδeq
  have hδI : ProjectionIndependent δ :=
    projectionIndependent_of_projMultiplicity_pos (by rw [← hmsm]; exact h)
  have hδT : δ ∈ η.powerset.filter (fun γ => δ ⊆ γ ∧ ProjectionIndependent γ) :=
    Finset.mem_filter.mpr ⟨hδ, subset_refl δ, hδI⟩
  obtain ⟨γ, hγT, hγmax⟩ := Finset.exists_max_image _ Finset.card ⟨δ, hδT⟩
  obtain ⟨hγη, hδγ, hγI⟩ := Finset.mem_filter.mp hγT
  refine ⟨γ, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨hγη, hγI, fun γ' hγ' hss hγ'I => ?_⟩
    have hle := hγmax γ' (Finset.mem_filter.mpr ⟨hγ', hδγ.trans hss.subset, hγ'I⟩)
    exact absurd (Finset.card_lt_card hss) (not_lt.mpr hle)
  · apply le_antisymm
    · exact projMultiplicity_le_maxWeight (Finset.mem_powerset.mp hγη)
    · rw [hmsm]
      exact hmono _ δ γ hδγ hγI

theorem IsCodefinite.of_subset_right {η γ τ : Finset (Fin (m + 1) → ℤ)} (h : IsCodefinite η γ) (hτ : τ ⊆ γ) : IsCodefinite η τ := by
  unfold IsCodefinite at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hτ.trans h1, h2.mono hτ, fun r hr hc => h3 r hr ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, hpos⟩ := hc.1
    exact ⟨u, hτ hu, hpos⟩
  · obtain ⟨u, hu, hneg⟩ := hc.2
    exact ⟨u, hτ hu, hneg⟩

theorem good_centre_of_parallel {τ : Finset (Fin (m + 1) → ℤ)} {q : Fin m → ℤ} (hne : τ.Nonempty)
    (hpar : InOpenParallelogram τ q) : IsProjectionIrregular τ := by
  unfold IsProjectionIrregular
  rintro ⟨hI, b, hsub⟩
  unfold InOpenParallelogram at hpar
  obtain ⟨a, ha, hq⟩ := hpar
  obtain ⟨u₀, hu₀⟩ := hne
  have hmem : ∀ u ∈ τ, primitivePart (projInt u) ∈ Set.range b := fun u hu =>
    hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun v => primitivePart (projInt v)) hu))
  obtain ⟨i₀, hi₀⟩ := hmem u₀ hu₀
  let w : Fin m → ℤ := fun j => b.coord i₀ (fun k => if j = k then 1 else 0)
  have key : ∀ x : Fin m → ℤ, ((b.coord i₀ x : ℤ) : ℚ) = ∑ j, toRatVec x j * (w j : ℚ) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ (b.coord i₀) x]
    push_cast
    simp only [toRatVec, w, smul_eq_mul, Int.cast_mul]
  have hcoord : ∀ u ∈ τ, b.coord i₀ (primitivePart (projInt u)) = if u = u₀ then 1 else 0 := by
    intro u hu
    obtain ⟨k, hk⟩ := hmem u hu
    rw [← hk, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hku : u = u₀
    · subst hku
      have : k = i₀ := b.injective (hk.trans hi₀.symm)
      simp [this]
    · have hki : k ≠ i₀ := by
        intro hki
        apply hku
        exact hI.injOn_primitivePart (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hu₀)
          (by simp only; rw [← hk, ← hi₀, hki])
      simp [hki, hku]
  have h1 : ((b.coord i₀ q : ℤ) : ℚ) = ∑ u ∈ τ, a u * ((b.coord i₀ (primitivePart (projInt u)) : ℤ) : ℚ) := by
    rw [key q, hq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have h2 : ∑ u ∈ τ, a u * ((b.coord i₀ (primitivePart (projInt u)) : ℤ) : ℚ) = a u₀ := by
    rw [Finset.sum_congr rfl (fun u hu => by rw [hcoord u hu])]
    simp [hu₀]
  rw [h2] at h1
  obtain ⟨hpos, hlt⟩ := ha u₀ hu₀
  rw [← h1] at hpos hlt
  have hp : (0 : ℤ) < b.coord i₀ q := by exact_mod_cast hpos
  have hl : b.coord i₀ q < 1 := by exact_mod_cast hlt
  omega

end Desingularization.WeakFactorization.Fans
