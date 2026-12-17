import Desingularization.WeakFactorization.Fans.StarProjectivity.StarCones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.StarProjectivity
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

lemma eq_height_smul_vertical {x : Fin (m + 1) → ℚ} (hp : projRat x = 0) : x = heightCoord x • vertical := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [heightCoord, vertical]
  · have hi : x (Fin.castSucc i) = 0 := congrFun hp i
    simp [heightCoord, vertical, hi]

lemma card_le_one_of_liesOver_empty (T : SimplicialFan (m + 1)) {κ} (hκ : κ ∈ T.cones) (ho : LiesOver ∅ κ) : κ.card ≤ 1 := by
  classical
  have hli := T.linearIndependent κ hκ
  have hsub : Set.range (fun w : (κ : Set (Fin (m + 1) → ℤ)) => toRatVec (w : Fin (m + 1) → ℤ)) ⊆
      (Submodule.span ℚ ({vertical} : Set (Fin (m + 1) → ℚ)) : Set (Fin (m + 1) → ℚ)) := by
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h0 := eq_zero_of_mem_cone_empty (projection_mem_cone_of_liesOver ho w.2)
    rw [eq_height_smul_vertical h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 := finrank_span_eq_card hli
  have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun w : (κ : Set (Fin (m + 1) → ℤ)) =>
      toRatVec (w : Fin (m + 1) → ℤ))) ≤
      Module.finrank ℚ (Submodule.span ℚ ({vertical} : Set (Fin (m + 1) → ℚ))) :=
    Submodule.finrank_mono (Submodule.span_le.mpr hsub)
  have h3 : Module.finrank ℚ (Submodule.span ℚ ({vertical} : Set (Fin (m + 1) → ℚ))) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℚ) ({vertical} : Set (Fin (m + 1) → ℚ))
  have h4 : Fintype.card (κ : Set (Fin (m + 1) → ℤ)) = κ.card := by simp
  omega

variable {S S' : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}

lemma liesOver_union (Δ₀ : RegularFan m) (h : IsStarSubdivision S' S τ v)
    (hl : ∀ σ ∈ S.cones, ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀) {σ₀} (h₀ : σ₀ ∈ Δ₀.cones)
    {ρ} (hu : ρ ∪ τ ∈ S.cones) (ho : LiesOver σ₀ (insert v ρ)) : LiesOver σ₀ (ρ ∪ τ) := by
  classical
  obtain ⟨τ₁, h₁, hτ₁⟩ := hl _ hu
  obtain ⟨c, hcc, hcpos⟩ := h.2.2.2.1.exists_pos_coefficients
  have hpv : projRat (toRatVec v) ∈ rationalCone σ₀ :=
    projection_mem_cone_of_liesOver ho (Finset.mem_insert_self _ _)
  apply liesOver_of_generators
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · exact projection_mem_cone_of_liesOver ho (Finset.mem_insert_of_mem hw)
  · have hsum : ∑ w ∈ τ, c w • projRat (toRatVec w) ∈ rationalCone σ₀ := by
      rw [← projection_sum_smul, ← hcc.2.2]
      exact hpv
    exact mem_face_of_sum_mem_regularFan Δ₀ h₀ h₁ τ c (fun w => projRat (toRatVec w)) hcpos
      (fun w hw' => projection_mem_cone_of_liesOver (σ₀ := τ₁) hτ₁ (Finset.mem_union_right _ hw')) hsum w hw

lemma exists_cone_liesOver_of_new_star_cone (Δ₀ : RegularFan m) (h : IsStarSubdivision S' S τ v) {F} (hF : IsProjectiveToricCobordism S Δ₀ F)
    {σ₀} (h₀ : σ₀ ∈ Δ₀.cones) {ρ} (hn : ¬ τ ⊆ ρ) (hu : ρ ∪ τ ∈ S.cones)
    (ho : LiesOver σ₀ (insert v ρ)) (hcard : (insert v ρ).card = σ₀.card + 1) :
    ∃ κ ∈ S.cones, τ ⊆ κ ∧ LiesOver σ₀ κ ∧ κ.card = σ₀.card + 1 ∧
      ∃ u ∈ τ, insert v ρ = insert v (κ.erase u) := by
  classical
  have hρ : ρ ∈ S.cones := S.subset_mem _ hu _ Finset.subset_union_left
  have hvρ : v ∉ ρ := S.not_mem_of_inRelativeInterior h.1 hρ h.2.2.2.1 hn
  have hcardρ : ρ.card = σ₀.card := by
    rw [Finset.card_insert_of_notMem hvρ] at hcard; omega
  have hlu : LiesOver σ₀ (ρ ∪ τ) := liesOver_union Δ₀ h hF.lies_over h₀ hu ho
  obtain ⟨u, huτ, huρ⟩ := Finset.not_subset.mp hn
  have key : ∃ κ ∈ S.cones, ρ ∪ τ ⊆ κ ∧ LiesOver σ₀ κ ∧ κ.card = σ₀.card + 1 := by
    rcases σ₀.eq_empty_or_nonempty with he | hne
    · subst he
      refine ⟨ρ ∪ τ, hu, subset_rfl, hlu, ?_⟩
      have hle := card_le_one_of_liesOver_empty S hu hlu
      have hpos : 0 < (ρ ∪ τ).card := Finset.card_pos.mpr ⟨u, Finset.mem_union_right _ huτ⟩
      simp only [Finset.card_empty, zero_add]
      omega
    · exact hF.exists_full_cone_over σ₀ h₀ hne _ hu hlu
  obtain ⟨κ, hκ, hsub, hlκ, hcκ⟩ := key
  have hτκ : τ ⊆ κ := Finset.subset_union_right.trans hsub
  have huκ : u ∈ κ := hτκ huτ
  have herase : κ.erase u = ρ := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨fun e => huρ (e ▸ hw), hsub (Finset.mem_union_left _ hw)⟩
    · rw [Finset.card_erase_of_mem huκ]
      omega
  exact ⟨κ, hκ, hτκ, hlκ, hcκ, u, huτ, by rw [herase]⟩

lemma isStarSubdivision_cones_lie_over {Δ₀ : RegularFan m} (h : IsStarSubdivision S' S τ v) {F} (hF : IsProjectiveToricCobordism S Δ₀ F) :
    ∀ σ ∈ S'.cones, ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ := by
  classical
  intro σ hσ
  rcases star_cone_cases h hσ with ⟨hσS, _⟩ | ⟨ρ, _, hn, hu, rfl⟩
  · exact hF.lies_over σ hσS
  · obtain ⟨σ₀, h₀, hl⟩ := hF.lies_over _ hu
    obtain ⟨u, _, huρ⟩ := Finset.not_subset.mp hn
    refine ⟨σ₀, h₀, ?_⟩
    have hsub : insert v ρ ⊆ insert v ((ρ ∪ τ).erase u) :=
      Finset.insert_subset_insert _ (fun w hw =>
        Finset.mem_erase.mpr ⟨fun e => huρ (e ▸ hw), Finset.mem_union_left _ hw⟩)
    exact (Set.image_mono ((cone_mono hsub).trans
      (cone_insert_erase_subset h Finset.subset_union_right u))).trans hl

lemma isStarSubdivision_cones_thick {Δ₀ : RegularFan m} (h : IsStarSubdivision S' S τ v) {F} (hF : IsProjectiveToricCobordism S Δ₀ F) :
    ∀ σ₀ ∈ Δ₀.cones, σ₀.Nonempty → ∀ σ ∈ S'.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ →
      ∃ σ' ∈ S'.cones, σ ⊆ σ' ∧ projRat '' rationalCone σ' ⊆ rationalCone σ₀ ∧ σ'.card = σ₀.card + 1 := by
  classical
  intro σ₀ h₀ hne σ hσ hl
  
  have exchange : ∀ κ ∈ S.cones, τ ⊆ κ → LiesOver σ₀ κ → κ.card = σ₀.card + 1 → ∀ u ∈ τ,
      insert v (κ.erase u) ∈ S'.cones ∧ LiesOver σ₀ (insert v (κ.erase u)) ∧
        (insert v (κ.erase u)).card = σ₀.card + 1 := by
    intro κ hκ hτκ hlκ hcκ u hu
    exact ⟨insert_erase_mem_star h hκ hτκ hu,
      (Set.image_mono (cone_insert_erase_subset h hτκ u)).trans hlκ,
      (card_insert_erase_centre h hκ hτκ hu).trans hcκ⟩
  rcases star_cone_cases h hσ with ⟨hσS, hnσ⟩ | ⟨ρ, _, hn, hu, rfl⟩
  · obtain ⟨κ, hκ, hσκ, hlκ, hcκ⟩ := hF.exists_full_cone_over σ₀ h₀ hne σ hσS hl
    by_cases hτκ : τ ⊆ κ
    · obtain ⟨u, huτ, huσ⟩ := Finset.not_subset.mp hnσ
      obtain ⟨hm, hl', hc'⟩ := exchange κ hκ hτκ hlκ hcκ u huτ
      refine ⟨_, hm, fun w hw => Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun e => huσ (e ▸ hw), hσκ hw⟩), hl', hc'⟩
    · exact ⟨κ, mem_star_of_not_subset h hκ hτκ, hσκ, hlκ, hcκ⟩
  · have hlu : LiesOver σ₀ (ρ ∪ τ) := liesOver_union Δ₀ h hF.lies_over h₀ hu hl
    obtain ⟨κ, hκ, hsub, hlκ, hcκ⟩ := hF.exists_full_cone_over σ₀ h₀ hne _ hu hlu
    obtain ⟨u, huτ, huρ⟩ := Finset.not_subset.mp hn
    obtain ⟨hm, hl', hc'⟩ := exchange κ hκ (Finset.subset_union_right.trans hsub) hlκ hcκ u huτ
    refine ⟨_, hm, Finset.insert_subset_insert _ (fun w hw =>
      Finset.mem_erase.mpr ⟨fun e => huρ (e ▸ hw), hsub (Finset.mem_union_left _ hw)⟩), hl', hc'⟩

end Desingularization.WeakFactorization.Fans.StarProjectivity
