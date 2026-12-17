import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.WeakFactorization.Fans.StarFactorization.Chains
import Desingularization.WeakFactorization.Fans.StarFactorization.MoveSteps
import Desingularization.WeakFactorization.Fans.StarFactorization.ProjectiveOverSelf
import Desingularization.WeakFactorization.Fans.StarFactorization.FiniteWalls
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans

open Relation Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans.StarFactorization

theorem _root_.Desingularization.WeakFactorization.Fans.exists_starSequence_of_moveSequence : MovesFactorIntoStars := by
  exact Desingularization.WeakFactorization.Fans.StarFactorization.exists_starSequence_of_moveSequence

theorem _root_.Desingularization.WeakFactorization.Fans.projOver_self : ProjectiveOverSelf := by
  intro m Δ₀
  refine ⟨0, fun σ₀ h₀ σ hσ hsub hcard => ⟨0, fun x hx => ⟨le_rfl, ?_⟩⟩⟩
  have hs : σ ⊆ σ₀ := StarFactorization.subset_of_cone_subset Δ₀ σ σ₀ hσ h₀ hsub
  have he : σ = σ₀ := Finset.eq_of_subset_of_card_le hs hcard.ge
  subst he
  simpa using hx

theorem moveSequence_of_slices (h1 : SliceIsRegularFan) (h2 : ExtremeSlicesAreEnds) (h3 : SliceConstantBetweenWalls) (h4 : WallsFinite) (h5 : WallCrossingIsMove) :
    MoveSequenceExists := by
  classical
  intro m Δ₀ Δ Δ' S F hΔ hΔ' hpΔ hpΔ' hcob hproj hgen hns
  have hex : ∀ a, ¬ IsWallValue S F a → ∃ D : RegularFan m,
      D.cones = sliceCones S F a ∧ D.IsRefinement Δ₀ ∧ D.IsProjectiveOver Δ₀ :=
    fun a ha => h1 m Δ₀ Δ Δ' S F hΔ hΔ' hcob hproj hns a ha
  let D : ℚ → RegularFan m := fun a =>
    if ha : IsWallValue S F a then Δ₀ else Classical.choose (hex a ha)
  have hD : ∀ a, ¬ IsWallValue S F a →
      (D a).cones = sliceCones S F a ∧ (D a).IsRefinement Δ₀ ∧ (D a).IsProjectiveOver Δ₀ := by
    intro a ha
    have e : D a = Classical.choose (hex a ha) := dif_neg ha
    rw [e]
    exact Classical.choose_spec (hex a ha)
  let W : Finset ℚ := (h4 m Δ₀ S F hproj).toFinset
  have hW : ∀ a, a ∈ W ↔ IsWallValue S F a := fun a => by simp [W]
  obtain ⟨A, hA⟩ := h2 m Δ₀ Δ Δ' S F hcob hproj
  have hsum : 0 ≤ ∑ w ∈ W, |w| := Finset.sum_nonneg (fun x _ => abs_nonneg x)
  set M : ℚ := |A| + ∑ w ∈ W, |w| + 1 with hMdef
  have hbound : ∀ w ∈ W, -M < w ∧ w < M := by
    intro w hw
    have h : |w| ≤ ∑ x ∈ W, |x| := Finset.single_le_sum (fun x _ => abs_nonneg x) hw
    have hlt : |w| < M := by rw [hMdef]; linarith [abs_nonneg A]
    exact abs_lt.mp hlt
  have hMnw : ¬ IsWallValue S F M := fun h => lt_irrefl _ (hbound M ((hW M).2 h)).2
  have hmMnw : ¬ IsWallValue S F (-M) := fun h => lt_irrefl _ (hbound (-M) ((hW _).2 h)).1
  have hMA : A ≤ M := by rw [hMdef]; linarith [le_abs_self A]
  have hM0 : -M ≤ M := by rw [hMdef]; linarith [abs_nonneg A]
  let Q : RegularFan m → Prop := fun X => X.IsRefinement Δ₀ ∧ X.IsProjectiveOver Δ₀
  let r : RegularFan m → RegularFan m → Prop := fun X Y => ElementaryMove Δ₀ X Y ∧ Q Y
  have hrt : ReflTransGen r (D (-M)) (D M) := by
    refine reflTransGen_of_finite_walls (IsWallValue S F) W hW D r ?_ ?_ _ (-M) M hmMnw hMnw hM0 rfl
    · intro a b ha hb hab hc
      refine ⟨Or.inl ?_, (hD b hb).2⟩
      rw [(hD a ha).1, (hD b hb).1]
      exact h3 m Δ₀ Δ Δ' S F hcob hproj a b hab hc
    · intro a b c ha hb hac hcb hc hd
      exact ⟨h5 m Δ₀ Δ Δ' S F hΔ hΔ' hcob hproj hgen hns a b c hac hcb hc hd (D a) (D b)
        (hD a ha).1 (hD b hb).1, (hD b hb).2⟩
  obtain ⟨l, G, hG0, hGl, hGQ, hGr⟩ :=
    exists_chain_of_reflTransGen r Q (fun x y h _ => h.2) hrt (hD (-M) hmMnw).2
  refine ⟨l, G, ?_, ?_, hGQ, fun i => (hGr i).1⟩
  · rw [hG0, (hD (-M) hmMnw).1]
    exact (hA M hMA).2
  · rw [hGl, (hD M hMnw).1]
    exact (hA M hMA).1

end Desingularization.WeakFactorization.Fans
