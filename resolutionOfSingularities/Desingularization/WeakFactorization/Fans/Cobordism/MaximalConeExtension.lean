import Desingularization.WeakFactorization.Fans.Cobordism.RationalProjection
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem subset_of_sum_mem_cone {m : ℕ} (Δ : RegularFan m) {Q Q' : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ.cones) (hQ' : Q' ∈ Δ.cones)
    (hx : ∑ w ∈ Q, toRatVec w ∈ rationalCone Q') : Q ⊆ Q' := by
  intro w hw
  by_contra hw'
  have hxQ : ∑ w ∈ Q, toRatVec w ∈ rationalCone Q :=
    sum_mem_cone' Q _ (fun v hv => toRatVec_mem_cone' hv)
  have hxI : ∑ w ∈ Q, toRatVec w ∈ rationalCone (Q ∩ Q') := by
    rw [← Δ.cone_inter Q hQ Q' hQ']
    exact ⟨hxQ, hx⟩
  obtain ⟨c, -, hc⟩ := mem_cone_iff'.1 hxI
  rw [sum_smul_toRatVec_eq_sum_ite Finset.inter_subset_left] at hc
  have h1 : ∑ v ∈ Q, toRatVec v = ∑ v ∈ Q, (fun _ => (1 : ℚ)) v • toRatVec v := by simp
  rw [h1] at hc
  have key := coeffs_eq_of_linearIndependent' (linearIndependent_of_mem_cones' Δ hQ) hc w hw
  simp [Finset.mem_inter, hw'] at key

theorem extendsToMaximalCone_of_cover (hfc : RefinementCoversCones) (hgi : UpperHeightIntegralOnRays) : ExtendsToMaximalCone := by
  intro m Δ₀ Δ' ψ hyp σ₀ P Q hadm hne
  obtain ⟨hσ₀, hPσ, hQ, hQσ, hQP⟩ := hadm
  obtain ⟨P', hP'⟩ : ∃ P' : Finset (Fin m → ℤ),
      P' = σ₀.filter (fun p => rationalCone Q ⊆ rationalCone (lexAbove σ₀ p)) := ⟨_, rfl⟩
  have hP'ne : P'.Nonempty := by
    obtain ⟨p, hp, hmin⟩ := σ₀.exists_min_image (fun v => toLex v) hne
    refine ⟨p, ?_⟩
    rw [hP', Finset.mem_filter]
    refine ⟨hp, ?_⟩
    have hall : lexAbove σ₀ p = σ₀ := by
      ext v
      simp only [lexAbove, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hmin v h⟩⟩
    rw [hall]
    exact hQσ
  obtain ⟨q, hq, hqmax⟩ := P'.exists_max_image (fun v => toLex v) hP'ne
  rw [hP', Finset.mem_filter] at hq
  obtain ⟨hqσ, hQq⟩ := hq
  have hmono : ∀ p ∈ σ₀, toLex p ≤ toLex q → lexAbove σ₀ q ⊆ lexAbove σ₀ p := by
    intro p _ hpq v hv
    simp only [lexAbove, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, le_trans hpq hv.2⟩
  have hP'eq : P' = σ₀.filter (fun p => toLex p ≤ toLex q) := by
    ext p
    constructor
    · intro hp
      have hp' := hp
      rw [hP', Finset.mem_filter] at hp'
      exact Finset.mem_filter.2 ⟨hp'.1, hqmax p hp⟩
    · intro hp
      rw [Finset.mem_filter] at hp
      rw [hP', Finset.mem_filter]
      exact ⟨hp.1, hQq.trans (cone_mono' (hmono p hp.1 hp.2))⟩
  have hFc : lexAbove σ₀ q ∈ Δ₀.cones := lexAbove_mem_cones' hσ₀ q
  have hxF : ∑ w ∈ Q, toRatVec w ∈ rationalCone (lexAbove σ₀ q) :=
    hQq (sum_mem_cone' Q _ (fun w hw => toRatVec_mem_cone' hw))
  obtain ⟨Q', hQ'c, hQ'F, hQ'card, hxQ'⟩ := hfc Δ₀ Δ' hyp.1 (lexAbove σ₀ q) hFc _ hxF
  have hQQ' : Q ⊆ Q' := subset_of_sum_mem_cone Δ' hQ hQ'c hxQ'
  have hadm' : AdmissibleFacePair Δ₀ Δ' σ₀ P' Q' := by
    refine ⟨hσ₀, ?_, hQ'c, hQ'F.trans (cone_mono' (lexAbove_subset σ₀ q)), ?_⟩
    · rw [hP'eq]
      exact Finset.filter_subset _ _
    · intro p hp
      rw [hP'eq, Finset.mem_filter] at hp
      exact hQ'F.trans (cone_mono' (hmono p hp.1 hp.2))
  have hP'σ : P' ⊆ σ₀ := hadm'.2.1
  refine ⟨P'.image lowerVertex ∪ Q'.image (upperVertex Δ₀ Δ' ψ), ?_, ?_⟩
  · unfold maximalConesOver
    rw [Finset.mem_filter]
    refine ⟨mem_cobordismCones_iff'.2 ⟨σ₀, P', Q', hadm', rfl⟩, ?_, ?_⟩
    · apply image_projRat_cone_subset_of_forall
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
        rw [projRat_toRatVec_lowerVertex]
        exact toRatVec_mem_cone' (hP'σ hp)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        rw [projRat_toRatVec_upperVertex]
        exact hadm'.2.2.2.1 (toRatVec_mem_cone' hw)
    · have hdisj : Disjoint (P'.image lowerVertex) (Q'.image (upperVertex Δ₀ Δ' ψ)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hv1
        obtain ⟨w, hw, hpw⟩ := Finset.mem_image.1 hv2
        have hpos := (hgi Δ₀ Δ' ψ hyp w (subset_rays_of_mem_cones' hQ'c hw)).2
        have hlast := congrArg (fun f => f (Fin.last m)) hpw
        simp only [upperVertex, lowerVertex, liftWithHeight_last'] at hlast
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ lowerVertex_injective',
        Finset.card_image_of_injective _ (upperVertex_injective' Δ₀ Δ' ψ), hQ'card]
      have hunion : P' ∪ lexAbove σ₀ q = σ₀ := by
        ext v
        rw [hP'eq, Finset.mem_union, Finset.mem_filter]
        simp only [lexAbove, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          exact (le_total (toLex v) (toLex q)).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)
      have hinter : P' ∩ lexAbove σ₀ q = {q} := by
        ext v
        rw [hP'eq, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
        simp only [lexAbove, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, h1⟩, _, h2⟩
          exact toLex.injective (le_antisymm h1 h2)
        · rintro rfl
          exact ⟨⟨hqσ, le_rfl⟩, hqσ, le_rfl⟩
      have hc := Finset.card_union_add_card_inter P' (lexAbove σ₀ q)
      rw [hunion, hinter, Finset.card_singleton] at hc
      omega
  · apply Finset.union_subset_union
    · apply Finset.image_subset_image
      intro p hp
      rw [hP', Finset.mem_filter]
      exact ⟨hPσ hp, hQP p hp⟩
    · exact Finset.image_subset_image hQQ'

end Desingularization.WeakFactorization.Fans.Cobordism
