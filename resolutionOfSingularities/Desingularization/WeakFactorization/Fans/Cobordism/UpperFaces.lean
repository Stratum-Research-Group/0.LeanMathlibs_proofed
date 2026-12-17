import Desingularization.WeakFactorization.Fans.Cobordism.LowerFaces
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

theorem heightCoord_eq_upperHeight_of_mem_upper_cone (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ'.cones) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone (Q.image (upperVertex Δ₀ Δ' ψ))) : heightCoord x = upperHeight Δ₀ Δ' ψ (projRat x) := by
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.mp hx
  rw [Finset.sum_image (fun a _ b _ hab => upperVertex_injective Δ₀ Δ' ψ hab), heightCoord_sum, projRat_sum]
  have e1 : ∀ w ∈ Q, heightCoord (c (upperVertex Δ₀ Δ' ψ w) • toRatVec (upperVertex Δ₀ Δ' ψ w))
      = c (upperVertex Δ₀ Δ' ψ w) * upperHeight Δ₀ Δ' ψ (toRatVec w) := by
    intro w hw
    rw [heightCoord_smul, toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem hQ hw), heightCoord_pointWithHeight]
  have e2 : ∀ w ∈ Q, projRat (c (upperVertex Δ₀ Δ' ψ w) • toRatVec (upperVertex Δ₀ Δ' ψ w))
      = c (upperVertex Δ₀ Δ' ψ w) • toRatVec w := by
    intro w hw
    rw [projRat_smul, toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem hQ hw), projRat_pointWithHeight]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
    upperHeight_sum_smul' hFC hGC h hQ (fun w => c (upperVertex Δ₀ Δ' ψ w)) (fun w => hc _)]

theorem exists_cone_graph_mem (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) {u : Fin m → ℚ} (hu : u ∈ rationalCone σ₀) :
    ∃ Q ∈ Δ'.cones, rationalCone Q ⊆ rationalCone σ₀ ∧ pointWithHeight u (upperHeight Δ₀ Δ' ψ u) ∈ rationalCone (Q.image (upperVertex Δ₀ Δ' ψ)) := by
  obtain ⟨Q, hQm, huQ⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hu
  have hQ : Q ∈ Δ'.cones := mem_cones_of_mem_maximalRefiningCones hQm
  refine ⟨Q, hQ, cone_subset_of_mem_maximalRefiningCones hQm, ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.mp huQ
  rw [mem_cone_iff]
  refine ⟨fun v => c (projInt v), fun v => hc _, ?_⟩
  rw [Finset.sum_image (fun a _ b _ hab => upperVertex_injective Δ₀ Δ' ψ hab),
    upperHeight_sum_smul' hFC hGC h hQ c (fun w => hc w)]
  apply ext_projRat_heightCoord
  · rw [projRat_pointWithHeight, projRat_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    dsimp only
    rw [projRat_smul, projInt_upperVertex, toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem hQ hw),
      projRat_pointWithHeight]
  · rw [heightCoord_pointWithHeight, heightCoord_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    dsimp only
    rw [heightCoord_smul, projInt_upperVertex, toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem hQ hw),
      heightCoord_pointWithHeight]

theorem image_upperVertex_mem_cobordismCones (h : CobordismHypotheses Δ₀ Δ' ψ) {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ'.cones) :
    Q.image (upperVertex Δ₀ Δ' ψ) ∈ cobordismCones Δ₀ Δ' ψ := by
  have hh := h
  obtain ⟨href, -⟩ := hh
  obtain ⟨-, hcov⟩ := href
  obtain ⟨σ₀, hσ₀, hsub⟩ := hcov Q hQ
  have hg : AdmissibleFacePair Δ₀ Δ' σ₀ ∅ Q := by
    unfold AdmissibleFacePair
    exact ⟨hσ₀, Finset.empty_subset _, hQ, hsub, fun p hp => by simp at hp⟩
  simpa using admissibleFacePair_mem_cobordismCones (ψ := ψ) hg

theorem upperFacesCharacterization_of (hSC : SupportCharacterization) (hGI : UpperHeightIntegralOnRays) (hGC : UpperHeightConcave) (hFC : RefinementCoversCones) : UpperFacesCharacterization := by
  intro m Δ₀ Δ' ψ h S hS σ
  unfold IsUpperBoundaryCone
  constructor
  · rintro ⟨hσS, hb⟩
    rw [hS] at hσS
    obtain ⟨σ₀, P, Q, hg, rfl⟩ := mem_cobordismCones_iff''.mp hσS
    have hg' := hg
    unfold AdmissibleFacePair at hg'
    obtain ⟨hσ₀, hPs, hQ, -, -⟩ := hg'
    refine ⟨Q, hQ, ?_⟩
    suffices hP : P = ∅ by subst hP; simp
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpσ₀ : p ∈ σ₀ := hPs hp
    have hxσ : toRatVec (lowerVertex p) ∈ rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) :=
      toRatVec_mem_cone (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    obtain ⟨ε, hε, hε'⟩ := hb _ hxσ
    have hpos := upperHeight_pos_of_mem_cone hFC hGC hGI h hσ₀ hpσ₀
    have ht0 : 0 < min (ε / 2) (upperHeight Δ₀ Δ' ψ (toRatVec p)) := lt_min (by linarith) hpos
    have htε : min (ε / 2) (upperHeight Δ₀ Δ' ψ (toRatVec p)) < ε :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    apply hε' _ ht0 htε
    rw [hSC Δ₀ Δ' ψ h S hS]
    have hpr : projRat (toRatVec (lowerVertex p)) = toRatVec p := by
      simp [lowerVertex]
    rw [projRat_add, projRat_smul, projRat_vertical, smul_zero, add_zero, hpr, heightCoord_add,
      heightCoord_smul, heightCoord_vertical, heightCoord_toRatVec_lowerVertex, mul_one, zero_add]
    refine ⟨?_, ht0.le, min_le_right _ _⟩
    exact Set.mem_iUnion₂.mpr ⟨σ₀, hσ₀, toRatVec_mem_cone hpσ₀⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨by rw [hS]; exact image_upperVertex_mem_cobordismCones h hQ, ?_⟩
    intro x hx
    refine ⟨1, one_pos, fun t ht _ hmem => ?_⟩
    rw [hSC Δ₀ Δ' ψ h S hS] at hmem
    have he := heightCoord_eq_upperHeight_of_mem_upper_cone hFC hGC hGI h hQ hx
    obtain ⟨-, -, hle⟩ := hmem
    rw [heightCoord_add, heightCoord_smul, heightCoord_vertical, projRat_add, projRat_smul, projRat_vertical,
      smul_zero, add_zero, he] at hle
    linarith

end Desingularization.WeakFactorization.Fans.Cobordism
