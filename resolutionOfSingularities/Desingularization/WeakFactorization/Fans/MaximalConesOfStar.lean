import Desingularization.WeakFactorization.Fans.StarSubdivisionExistence
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem mem_maximalCones {S : SimplicialFan (m + 1)} {κ : Finset (Fin (m + 1) → ℤ)} :
    κ ∈ maximalCones S ↔ κ ∈ S.cones ∧ ∀ η ∈ S.cones, κ ⊆ η → η = κ := by
  unfold maximalCones
  exact Finset.mem_filter

theorem exists_mem_maximalCones_superset (S : SimplicialFan (m + 1)) {ρ : Finset (Fin (m + 1) → ℤ)} (hρ : ρ ∈ S.cones) :
    ∃ κ ∈ maximalCones S, ρ ⊆ κ := by
  obtain ⟨κ, hκ, hmax⟩ := Finset.exists_max_image (S.cones.filter (fun η => ρ ⊆ η)) Finset.card
    ⟨ρ, Finset.mem_filter.2 ⟨hρ, Finset.Subset.refl ρ⟩⟩
  rw [Finset.mem_filter] at hκ
  refine ⟨κ, mem_maximalCones.2 ⟨hκ.1, fun η hη hκη => ?_⟩, hκ.2⟩
  exact (Finset.eq_of_subset_of_card_le hκη
    (hmax η (Finset.mem_filter.2 ⟨hη, hκ.2.trans hκη⟩))).symm

theorem erase_union_eq_of_subset_of_mem {κ τ : Finset (Fin (m + 1) → ℤ)} {u : Fin (m + 1) → ℤ} (hτκ : τ ⊆ κ)
    (hu : u ∈ τ) :
    κ.erase u ∪ τ = κ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (⟨-, hx⟩ | hx)
    · exact hx
    · exact hτκ hx
  · intro hx
    by_cases hxu : x = u
    · rw [hxu]
      exact Or.inr hu
    · exact Or.inl ⟨hxu, hx⟩

section
variable {S S' : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}

theorem IsStarSubdivision.mem_cones_iff (h : IsStarSubdivision S' S τ v) (σ : Finset (Fin (m + 1) → ℤ)) :
    σ ∈ S'.cones ↔ (σ ∈ S.cones ∧ ¬ τ ⊆ σ) ∨
      ∃ ρ, (ρ ∈ S.cones ∧ ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ S.cones) ∧ insert v ρ = σ := by
  obtain ⟨-, -, -, -, hcones⟩ := h
  rw [hcones]
  unfold starCones
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]

theorem IsStarSubdivision.mem_of_not_subset (h : IsStarSubdivision S' S τ v) {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    (hn : ¬ τ ⊆ η) : η ∈ S'.cones := by
  exact (h.mem_cones_iff η).2 (Or.inl ⟨hη, hn⟩)

theorem IsStarSubdivision.insert_erase_mem (h : IsStarSubdivision S' S τ v) {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones)
    (hτκ : τ ⊆ κ) {u : Fin (m + 1) → ℤ} (hu : u ∈ τ) : insert v (κ.erase u) ∈ S'.cones := by
  refine (h.mem_cones_iff _).2 (Or.inr ⟨κ.erase u, ⟨S.subset_mem κ hκ _ (Finset.erase_subset u κ),
    fun hsub => Finset.notMem_erase u κ (hsub hu), ?_⟩, rfl⟩)
  rw [erase_union_eq_of_subset_of_mem hτκ hu]
  exact hκ

private theorem mem_span_of_sum {n : ℕ} (t : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℚ) :
    ∑ u ∈ t, c u • toRatVec u ∈ Submodule.span ℚ (toRatVec '' (↑t : Set (Fin n → ℤ))) :=
  Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)

private theorem mem_span_of_mem_rationalCone {n : ℕ} {s : Finset (Fin n → ℤ)} {x : Fin n → ℚ}
    (hx : x ∈ rationalCone s) : x ∈ Submodule.span ℚ (toRatVec '' (↑s : Set (Fin n → ℤ))) := by
  simp only [rationalCone, Set.mem_ofPred_eq] at hx
  obtain ⟨c, -, rfl⟩ := hx
  exact mem_span_of_sum s c

private theorem not_mem_span_of_linearIndependent {n : ℕ} {σ t : Finset (Fin n → ℤ)}
    (hli : LinearIndependent ℚ fun (w : ↥(↑σ : Set (Fin n → ℤ))) => toRatVec (w : Fin n → ℤ))
    {x : Fin n → ℤ} (hx : x ∈ σ) (ht : t ⊆ σ) (hxt : x ∉ t)
    (hspan : toRatVec x ∈ Submodule.span ℚ (toRatVec '' (↑t : Set (Fin n → ℤ)))) : False := by
  have key := hli.notMem_span_image (s := {w : ↥(↑σ : Set (Fin n → ℤ)) | (w : Fin n → ℤ) ∈ t})
    (x := ⟨x, hx⟩) hxt
  have himg : (fun w : ↥(↑σ : Set (Fin n → ℤ)) => toRatVec (w : Fin n → ℤ)) ''
      {w : ↥(↑σ : Set (Fin n → ℤ)) | (w : Fin n → ℤ) ∈ t} = toRatVec '' (↑t : Set (Fin n → ℤ)) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ht ha⟩, ha, rfl⟩
  rw [himg] at key
  exact key hspan

private theorem mem_of_mem_of_inRelativeInterior {n : ℕ} {F : SimplicialFan n} {κ t : Finset (Fin n → ℤ)}
    {w : Fin n → ℤ} (hκ : κ ∈ F.cones) (htκ : t ⊆ κ) (hint : InRelativeInterior t w) (hwκ : w ∈ κ) :
    w ∈ t := by
  by_contra hwt
  obtain ⟨c, -, hc⟩ := hint
  refine not_mem_span_of_linearIndependent (F.linearIndependent κ hκ) hwκ htκ hwt ?_
  rw [hc]
  exact mem_span_of_sum t c

private theorem eq_of_mem_of_inRelativeInterior {n : ℕ} {F : SimplicialFan n} {t : Finset (Fin n → ℤ)}
    {w : Fin n → ℤ} (ht : t ∈ F.cones) (hint : InRelativeInterior t w) (hwt : w ∈ t)
    {u : Fin n → ℤ} (hu : u ∈ t) : u = w := by
  by_contra hne
  obtain ⟨c, hcpos, hc⟩ := hint
  have key : toRatVec u = (c u)⁻¹ • (toRatVec w - ∑ x ∈ t.erase u, c x • toRatVec x) := by
    rw [hc, ← Finset.add_sum_erase t _ hu, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ (hcpos u hu).ne', one_smul]
  refine not_mem_span_of_linearIndependent (F.linearIndependent t ht) hu (Finset.erase_subset u t)
    (Finset.notMem_erase u t) ?_
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨w, Finset.mem_erase.2 ⟨fun e => hne e.symm, hwt⟩, rfl⟩)
    (mem_span_of_sum _ c))

theorem IsStarSubdivision.centre_not_mem (h : IsStarSubdivision S' S τ v) {ρ : Finset (Fin (m + 1) → ℤ)} (hρ : ρ ∈ S.cones)
    (hn : ¬ τ ⊆ ρ) : v ∉ ρ := by
  obtain ⟨hτS, -, -, hint, -⟩ := h
  intro hvρ
  have hvτ : v ∈ τ := by
    by_contra hvt
    have h1 : toRatVec v ∈ rationalCone ρ := by
      simp only [rationalCone, Set.mem_ofPred_eq]
      refine ⟨fun w => if w = v then 1 else 0, fun w => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · rw [Finset.sum_eq_single v (fun w _ hwv => by simp [hwv]) (fun hv => absurd hvρ hv)]
        simp
        rfl
    have h2 : toRatVec v ∈ rationalCone τ := by
      obtain ⟨c, hcpos, hc⟩ := hint
      simp only [rationalCone, Set.mem_ofPred_eq]
      refine ⟨fun w => if w ∈ τ then c w else 0, fun w => ?_, ?_⟩
      · dsimp only
        split_ifs with hw
        · exact (hcpos w hw).le
        · exact le_rfl
      · rw [hc]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp [hw]
        rfl
    have h3 : toRatVec v ∈ rationalCone (ρ ∩ τ) := by
      rw [← S.cone_inter ρ hρ τ hτS]
      exact ⟨h1, h2⟩
    exact not_mem_span_of_linearIndependent (S.linearIndependent ρ hρ) hvρ
      (fun x hx => (Finset.mem_inter.1 hx).1) (fun hm => hvt (Finset.mem_inter.1 hm).2)
      (mem_span_of_mem_rationalCone h3)
  apply hn
  intro u hu
  rw [eq_of_mem_of_inRelativeInterior hτS hint hvτ hu]
  exact hvρ

theorem maximalCones_of_isStarSubdivision (h : IsStarSubdivision S' S τ v) :
    maximalCones S' = (maximalCones S).filter (fun κ => ¬ τ ⊆ κ) ∪
      ((maximalCones S).filter (fun κ => τ ⊆ κ)).biUnion
        (fun κ => τ.image (fun u => insert v (κ.erase u))) := by
  have hτS : τ ∈ S.cones := by
    obtain ⟨h1, -⟩ := h
    exact h1
  have hint : InRelativeInterior τ v := by
    obtain ⟨-, -, -, h4, -⟩ := h
    exact h4
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσS', hσmax⟩ := mem_maximalCones.1 hσ
    rcases (h.mem_cones_iff σ).1 hσS' with ⟨hσS, hnσ⟩ | ⟨ρ, ⟨hρS, hnρ, hρτ⟩, rfl⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_filter, mem_maximalCones]
      refine ⟨⟨hσS, fun η hη hση => ?_⟩, hnσ⟩
      by_cases hτη : τ ⊆ η
      · exfalso
        obtain ⟨u, huτ, huσ⟩ := Finset.not_subset.1 hnσ
        have hsub : σ ⊆ insert v (η.erase u) := fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => huσ (e ▸ hx), hση hx⟩)
        have heq := hσmax _ (h.insert_erase_mem hη hτη huτ) hsub
        apply h.centre_not_mem hσS hnσ
        rw [← heq]
        exact Finset.mem_insert_self _ _
      · exact hσmax η (h.mem_of_not_subset hη hτη) hση
    · apply Finset.mem_union_right
      obtain ⟨κ, hκ, hρτκ⟩ := exists_mem_maximalCones_superset S hρτ
      obtain ⟨u, huτ, huρ⟩ := Finset.not_subset.1 hnρ
      have hτκ : τ ⊆ κ := fun x hx => hρτκ (Finset.mem_union_right ρ hx)
      have hκS : κ ∈ S.cones := (mem_maximalCones.1 hκ).1
      rw [Finset.mem_biUnion]
      refine ⟨κ, Finset.mem_filter.2 ⟨hκ, hτκ⟩, Finset.mem_image.2 ⟨u, huτ, ?_⟩⟩
      apply hσmax _ (h.insert_erase_mem hκS hτκ huτ)
      exact Finset.insert_subset_insert v (fun x hx =>
        Finset.mem_erase.2 ⟨fun e => huρ (e ▸ hx), hρτκ (Finset.mem_union_left τ hx)⟩)
  · intro hσ
    rcases Finset.mem_union.1 hσ with hσ1 | hσ2
    · obtain ⟨hσM, hnτ⟩ := Finset.mem_filter.1 hσ1
      obtain ⟨hσS, hσmax⟩ := mem_maximalCones.1 hσM
      rw [mem_maximalCones]
      refine ⟨h.mem_of_not_subset hσS hnτ, fun η hη hση => ?_⟩
      rcases (h.mem_cones_iff η).1 hη with ⟨hηS, -⟩ | ⟨ρ, ⟨hρS, hnρ, hρτ⟩, rfl⟩
      · exact hσmax η hηS hση
      · exfalso
        have hvσ : v ∉ σ := h.centre_not_mem hσS hnτ
        have hσρ : σ ⊆ ρ := fun x hx => by
          rcases Finset.mem_insert.1 (hση hx) with e | e
          · rw [e] at hx
            exact absurd hx hvσ
          · exact e
        have h1 : ρ ∪ τ = σ := hσmax _ hρτ (fun x hx => Finset.mem_union_left τ (hσρ hx))
        apply hnτ
        intro x hx
        rw [← h1]
        exact Finset.mem_union_right ρ hx
    · rw [Finset.mem_biUnion] at hσ2
      obtain ⟨κ, hκf, hσimg⟩ := hσ2
      obtain ⟨hκM, hτκ⟩ := Finset.mem_filter.1 hκf
      obtain ⟨u, huτ, rfl⟩ := Finset.mem_image.1 hσimg
      obtain ⟨hκS, hκmax⟩ := mem_maximalCones.1 hκM
      rw [mem_maximalCones]
      refine ⟨h.insert_erase_mem hκS hτκ huτ, fun η hη hsub => ?_⟩
      rcases (h.mem_cones_iff η).1 hη with ⟨hηS, hnη⟩ | ⟨ρ, ⟨hρS, hnρ, hρτ⟩, rfl⟩
      · exact absurd (hsub (Finset.mem_insert_self v _)) (h.centre_not_mem hηS hnη)
      · have hκsub : κ ⊆ ρ ∪ τ := fun x hx => by
          by_cases hxu : x = u
          · rw [hxu]
            exact Finset.mem_union_right ρ huτ
          · rcases Finset.mem_insert.1
              (hsub (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxu, hx⟩))) with e | e
            · rw [e] at hx ⊢
              exact Finset.mem_union_right ρ (mem_of_mem_of_inRelativeInterior hκS hτκ hint hx)
            · exact Finset.mem_union_left τ e
        have h1 : ρ ∪ τ = κ := hκmax _ hρτ hκsub
        have hρκ : ρ ⊆ κ := fun x hx => by
          rw [← h1]
          exact Finset.mem_union_left τ hx
        have huρ : u ∉ ρ := by
          intro huρ
          apply hnρ
          intro x hx
          by_cases hxu : x = u
          · rw [hxu]
            exact huρ
          · rcases Finset.mem_insert.1
              (hsub (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxu, hτκ hx⟩))) with e | e
            · rw [e] at hx hxu
              exact absurd (eq_of_mem_of_inRelativeInterior hτS hint hx huτ).symm hxu
            · exact e
        exact Finset.Subset.antisymm
          (Finset.insert_subset_insert v (fun x hx =>
            Finset.mem_erase.2 ⟨fun e => huρ (e ▸ hx), hρκ hx⟩)) hsub

end

end Desingularization.WeakFactorization.Fans
