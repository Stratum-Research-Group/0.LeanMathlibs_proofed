import Desingularization.SemistableReduction.TaylorPolydiscs.MaximalGraphCompleteness
open Polynomial

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

def IsRelativelyAlgClosed (A : Subfield E₁) : Prop :=
  ∀ x : E₁, ∀ q : E₁[X], q ≠ 0 → (∀ i, q.coeff i ∈ A) → q.eval x = 0 → x ∈ A

lemma exists_isRoot_of_maximal [CompleteSpace E₁] [CompleteSpace E₂] [IsAlgClosed E₁] [IsAlgClosed E₂]
    {A : Subfield E₁} (hA : IsClosed (A : Set E₁)) (hAalg : IsRelativelyAlgClosed A)
    {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (p : G[X]) (hp : 0 < p.natDegree) :
    ∃ c : G, p.IsRoot c := by
  letI : Field G := (isField_of_maximal hG).toField
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eval₂_eq_zero (graphFst G) p
    (by rw [degree_eq_natDegree hp0]; exact_mod_cast hp.ne')
  by_cases hr : ∃ c, graphFst G c = b
  · obtain ⟨c, rfl⟩ := hr
    refine ⟨c, ?_⟩
    apply graphFst_injective hG.prop
    rw [map_zero, ← hb, eval₂_at_apply]
  · exfalso
    have hbA : b ∈ A := hAalg b (p.map (graphFst G)) ((Polynomial.map_ne_zero_iff (graphFst G).injective).2 hp0)
      (fun i => by rw [coeff_map]; exact (hG.prop _ (p.coeff i).2).2) (by rw [eval_map]; exact hb)
    have hy : ∃ y : E₂, ∀ q : G[X], ‖q.eval₂ (graphFst G) b‖ = ‖q.eval₂ (graphSnd G) y‖ := by
      by_cases hnt : ∃ x : G, 1 < ‖graphFst G x‖
      · exact exists_norm_eval₂_eq_of_isComplete (graphFst G) (graphSnd G) (norm_graphFst_eq hG.prop) (isComplete_range_graphFst_of_maximal hA hG) hnt b p hp0 hb
      · push Not at hnt
        refine exists_norm_eval₂_eq_of_trivial_norm (graphFst G) (graphSnd G) (norm_graphFst_eq hG.prop) (fun c hc => ?_) b p hp0 hb
        have hpos : 0 < ‖graphFst G c‖ := norm_pos_iff.2 ((map_ne_zero (graphFst G)).2 hc)
        apply le_antisymm (hnt c)
        have := hnt c⁻¹
        rw [map_inv₀, norm_inv] at this
        exact (inv_le_one₀ hpos).1 this
    obtain ⟨y, hy⟩ := hy
    exact hr ⟨⟨_, mem_of_maximal_of_norm_eval₂_eq hG b y hbA hy⟩, rfl⟩

lemma norm_eval₂_eq_of_dist_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (b : E₁) (y : E₂)
    (h : ∀ c : G, ‖b - graphFst G c‖ = ‖y - graphSnd G c‖) :
    ∀ p : G[X], ‖p.eval₂ (graphFst G) b‖ = ‖p.eval₂ (graphSnd G) y‖ := by
  intro p
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [eq_C_of_natDegree_eq_zero hn]
    simp only [eval₂_C]
    exact norm_graphFst_eq hG _
  · obtain ⟨c, hc⟩ := hroot p (hn ▸ hpos)
    set q := p /ₘ (X - C c) with hq
    have e : (X - C c) * q = p := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq0 : q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e
      rw [← e, natDegree_zero] at hn
      omega
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq0
    rw [e, natDegree_X_sub_C] at hdeg
    rw [← e, eval₂_mul, eval₂_mul, norm_mul, norm_mul]
    simp only [eval₂_sub, eval₂_X, eval₂_C]
    rw [h c, ih _ (by omega) q rfl]

lemma false_of_maximal_of_forall_exists_closer {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hS : Desingularization.AbsorbingWords.SphericallyComplete E₂)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (b : E₁) (hbA : b ∈ A)
    (h : ∀ c : G, ∃ c' : G, ‖b - graphFst G c'‖ < ‖b - graphFst G c‖) : False := by
  have key : ∀ c d : G, ‖b - graphFst G c‖ ≤ ‖b - graphFst G d‖ → ‖graphSnd G c - graphSnd G d‖ ≤ ‖b - graphFst G d‖ :=
    fun c d hcd => by
      rw [← norm_graphFst_sub_eq hG.prop]
      have : graphFst G c - graphFst G d = (b - graphFst G d) - (b - graphFst G c) := by ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]; exact max_le le_rfl hcd
  obtain ⟨y, hy⟩ := hS (Set.range fun c : G => (graphSnd G c, ‖b - graphFst G c‖)) (Set.range_nonempty _) (by
    rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    rcases le_total ‖b - graphFst G c‖ ‖b - graphFst G d‖ with hcd | hcd
    · exact ⟨graphSnd G c, Metric.mem_closedBall_self (norm_nonneg _), by
        rw [mem_closedBall_iff_norm]; exact key c d hcd⟩
    · exact ⟨graphSnd G d, by rw [mem_closedBall_iff_norm]; exact key d c hcd,
        Metric.mem_closedBall_self (norm_nonneg _)⟩)
  have hy' : ∀ c, ‖y - graphSnd G c‖ ≤ ‖b - graphFst G c‖ := fun c => by
    have := Set.mem_iInter₂.mp hy _ ⟨c, rfl⟩
    rwa [mem_closedBall_iff_norm] at this
  have heq : ∀ c, ‖b - graphFst G c‖ = ‖y - graphSnd G c‖ := fun c => by
    obtain ⟨c', hc'⟩ := h c
    have h1 : ‖graphSnd G c' - graphSnd G c‖ = ‖b - graphFst G c‖ := by
      rw [← norm_graphFst_sub_eq hG.prop]
      have : graphFst G c' - graphFst G c = (b - graphFst G c) + -(b - graphFst G c') := by ring
      rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact hc'.ne'), norm_neg, max_eq_left hc'.le]
    have : y - graphSnd G c = (y - graphSnd G c') + (graphSnd G c' - graphSnd G c) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [h1]; exact ((hy' c').trans_lt hc').ne), h1,
      max_eq_right ((hy' c').trans hc'.le)]
  have hmem := mem_of_maximal_of_norm_eval₂_eq hG b y hbA (norm_eval₂_eq_of_dist_eq hG.prop hroot b y heq)
  obtain ⟨c', hc'⟩ := h ⟨_, hmem⟩
  have : ‖b - graphFst G ⟨_, hmem⟩‖ = 0 := by simp [graphFst]
  rw [this] at hc'
  exact (norm_nonneg _).not_gt hc'

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
