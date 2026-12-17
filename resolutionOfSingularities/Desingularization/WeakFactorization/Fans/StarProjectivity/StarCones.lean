import Desingularization.WeakFactorization.Fans.StarProjectivity.DualBases
import Desingularization.WeakFactorization.Fans.StarSubdivisionSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.StarProjectivity
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {d : ℕ}

lemma eq_zero_of_mem_cone_empty {x : Fin d → ℚ} (hx : x ∈ rationalCone (∅ : Finset (Fin d → ℤ))) : x = 0 := by
  obtain ⟨c, -, rfl⟩ := mem_cone_iff.mp hx
  simp

lemma cast_ne_zero_of_isPrimitive {w : Fin d → ℤ} (hw : IsPrimitive w) : toRatVec w ≠ 0 := by
  intro h0
  have hw0 : ∀ i, w i = 0 := fun i => by simpa [toRatVec] using congrFun h0 i
  have hg : Finset.univ.gcd w = 0 := Finset.gcd_eq_zero_iff.mpr (fun i _ => hw0 i)
  unfold IsPrimitive at hw
  rw [hg] at hw
  exact absurd hw zero_ne_one

private lemma sum_ite_smul_of_subset {s t : Finset (Fin d → ℤ)} (hts : t ⊆ s) (f : (Fin d → ℤ) → ℚ) :
    ∑ u ∈ s, (if u ∈ t then f u else 0) • toRatVec u = ∑ u ∈ t, f u • toRatVec u := by
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]

private lemma coeff_eq_of_sum_eq (T : SimplicialFan d) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ T.cones)
    {a b : (Fin d → ℤ) → ℚ} (h : ∑ u ∈ σ, a u • toRatVec u = ∑ u ∈ σ, b u • toRatVec u) :
    ∀ u ∈ σ, a u = b u := by
  have hli : LinearIndepOn ℚ toRatVec (σ : Set (Fin d → ℤ)) := T.linearIndependent σ hσ
  have key : ∑ u ∈ σ, (a u - b u) • toRatVec u = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  intro u hu
  exact sub_eq_zero.mp (linearIndepOn_finset_iff.mp hli (fun x => a x - b x) key u hu)

lemma generator_mem_of_cast_mem_cone (T : SimplicialFan d) {β κ : Finset (Fin d → ℤ)} (hβ : β ∈ T.cones) (hκ : κ ∈ T.cones) {w} (hw : w ∈ β)
    (hc : toRatVec w ∈ rationalCone κ) : w ∈ κ := by
  have hmem : toRatVec w ∈ rationalCone (β ∩ κ) := by
    rw [← T.cone_inter β hβ κ hκ]
    exact ⟨cast_mem_cone hw, hc⟩
  obtain ⟨c, -, hcw⟩ := mem_cone_iff.mp hmem
  have e1 : ∑ u ∈ β, (if u ∈ ({w} : Finset (Fin d → ℤ)) then (1 : ℚ) else 0) • toRatVec u =
      ∑ u ∈ β, (if u ∈ β ∩ κ then c u else 0) • toRatVec u := by
    rw [sum_ite_smul_of_subset (Finset.singleton_subset_iff.mpr hw),
      sum_ite_smul_of_subset Finset.inter_subset_left, ← hcw]
    simp
  have key := coeff_eq_of_sum_eq T hβ e1 w hw
  by_contra hwk
  have hn : w ∉ β ∩ κ := fun hx => hwk (Finset.mem_inter.mp hx).2
  rw [if_pos (Finset.mem_singleton_self w), if_neg hn] at key
  exact one_ne_zero key

variable {S S' : SimplicialFan d} {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ}

lemma mem_star_of_not_subset (h : IsStarSubdivision S' S τ v) {σ} (hσ : σ ∈ S.cones) (hn : ¬ τ ⊆ σ) : σ ∈ S'.cones := by
  obtain ⟨-, -, -, -, hS'⟩ := h
  rw [hS']
  unfold starCones
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, hn⟩)

lemma insert_mem_star (h : IsStarSubdivision S' S τ v) {ρ} (hρ : ρ ∈ S.cones) (hn : ¬ τ ⊆ ρ) (hu : ρ ∪ τ ∈ S.cones) :
    insert v ρ ∈ S'.cones := by
  obtain ⟨-, -, -, -, hS'⟩ := h
  rw [hS']
  unfold starCones
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hn, hu⟩, rfl⟩)

lemma star_cone_cases (h : IsStarSubdivision S' S τ v) {σ'} (hσ' : σ' ∈ S'.cones) :
    (σ' ∈ S.cones ∧ ¬ τ ⊆ σ') ∨ ∃ ρ ∈ S.cones, ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ S.cones ∧ σ' = insert v ρ := by
  obtain ⟨-, -, -, -, hS'⟩ := h
  rw [hS'] at hσ'
  unfold starCones at hσ'
  rcases Finset.mem_union.mp hσ' with h1 | h1
  · exact Or.inl (Finset.mem_filter.mp h1)
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨hρS, hn, hu⟩ := Finset.mem_filter.mp hρ
    exact Or.inr ⟨ρ, hρS, hn, hu, rfl⟩

lemma insert_erase_mem_star (h : IsStarSubdivision S' S τ v) {κ} (hκ : κ ∈ S.cones) (hτκ : τ ⊆ κ) {u} (hu : u ∈ τ) :
    insert v (κ.erase u) ∈ S'.cones := by
  apply insert_mem_star h (S.subset_mem κ hκ _ (Finset.erase_subset u κ))
  · intro hsub
    simpa using hsub hu
  · have hunion : κ.erase u ∪ τ = κ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, hx⟩ | hx)
        · exact hx
        · exact hτκ hx
      · intro hx
        by_cases hxu : x = u
        · right
          rw [hxu]
          exact hu
        · left
          exact ⟨hxu, hx⟩
    rw [hunion]
    exact hκ

lemma centre_not_mem_erase (h : IsStarSubdivision S' S τ v) {κ} (hκ : κ ∈ S.cones) (hτκ : τ ⊆ κ) {u} (hu : u ∈ τ) :
    v ∉ κ.erase u := by
  obtain ⟨-, -, -, ⟨c, hcpos, hcv⟩, -⟩ := h
  intro hv
  obtain ⟨hvu, hvκ⟩ := Finset.mem_erase.mp hv
  have e1 : ∑ x ∈ κ, (if x ∈ ({v} : Finset (Fin d → ℤ)) then (1 : ℚ) else 0) • toRatVec x =
      ∑ x ∈ κ, (if x ∈ τ then c x else 0) • toRatVec x := by
    rw [sum_ite_smul_of_subset (Finset.singleton_subset_iff.mpr hvκ), sum_ite_smul_of_subset hτκ, ← hcv]
    simp
  have key := coeff_eq_of_sum_eq S hκ e1 u (hτκ hu)
  have hne : u ∉ ({v} : Finset (Fin d → ℤ)) := by
    rw [Finset.mem_singleton]
    exact fun h' => hvu h'.symm
  rw [if_neg hne, if_pos hu] at key
  exact (hcpos u hu).ne key

lemma centre_not_mem_cone (h : IsStarSubdivision S' S τ v) {κ} (hκ : κ ∈ S.cones) (hn : ¬ τ ⊆ κ) : toRatVec v ∉ rationalCone κ := by
  obtain ⟨hτ, -, -, ⟨c, hcpos, hcv⟩, -⟩ := h
  intro hvk
  have hvτ : toRatVec v ∈ rationalCone τ := by
    rw [mem_cone_iff]
    refine ⟨fun x => if x ∈ τ then c x else 0, fun x => ?_, ?_⟩
    · dsimp only
      split_ifs with hx
      · exact (hcpos x hx).le
      · exact le_rfl
    · rw [hcv]
      exact (sum_ite_smul_of_subset (Finset.Subset.refl τ) c).symm
  have hint : toRatVec v ∈ rationalCone (τ ∩ κ) := by
    rw [← S.cone_inter τ hτ κ hκ]
    exact ⟨hvτ, hvk⟩
  obtain ⟨e, -, hev⟩ := mem_cone_iff.mp hint
  obtain ⟨x, hxτ, hxκ⟩ := Finset.not_subset.mp hn
  have e1 : ∑ y ∈ τ, (if y ∈ τ then c y else 0) • toRatVec y =
      ∑ y ∈ τ, (if y ∈ τ ∩ κ then e y else 0) • toRatVec y := by
    rw [sum_ite_smul_of_subset (Finset.Subset.refl τ), sum_ite_smul_of_subset Finset.inter_subset_left, ← hcv, ← hev]
  have key := coeff_eq_of_sum_eq S hτ e1 x hxτ
  rw [if_pos hxτ, if_neg (fun hx => hxκ (Finset.mem_inter.mp hx).2)] at key
  exact (hcpos x hxτ).ne' key

lemma centre_mem_cone (h : IsStarSubdivision S' S τ v) {κ} (hτκ : τ ⊆ κ) : toRatVec v ∈ rationalCone κ := by
  obtain ⟨-, -, -, ⟨c, hcpos, hcv⟩, -⟩ := h
  rw [mem_cone_iff]
  refine ⟨fun x => if x ∈ τ then c x else 0, fun x => ?_, ?_⟩
  · dsimp only
    split_ifs with hx
    · exact (hcpos x hx).le
    · exact le_rfl
  · rw [hcv]
    exact (sum_ite_smul_of_subset hτκ c).symm

lemma cone_insert_erase_subset (h : IsStarSubdivision S' S τ v) {κ} (hτκ : τ ⊆ κ) (u) : rationalCone (insert v (κ.erase u)) ⊆ rationalCone κ := by
  apply cone_subset_of_generators
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact centre_mem_cone h hτκ
  · exact cast_mem_cone (Finset.mem_of_mem_erase hw')

lemma card_insert_erase_centre (h : IsStarSubdivision S' S τ v) {κ} (hκ : κ ∈ S.cones) (hτκ : τ ⊆ κ) {u} (hu : u ∈ τ) :
    (insert v (κ.erase u)).card = κ.card := by
  have hv := centre_not_mem_erase h hκ hτκ hu
  have huκ := hτκ hu
  rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem huκ]
  have hpos := Finset.card_pos.mpr ⟨u, huκ⟩
  omega

end Desingularization.WeakFactorization.Fans.StarProjectivity
