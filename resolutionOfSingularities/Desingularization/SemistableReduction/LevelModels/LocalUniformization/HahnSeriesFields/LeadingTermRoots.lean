import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SameLeadingTerm

open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LeadingTerms

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {K : Type*} [Field K]
  (φ ψ : K →+* F)

lemma sameLeadingTerm_sub_of_norm_le (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (b y : F) (c d : K) (h1 : ‖b - φ c‖ ≤ ‖b - φ d‖)
    (h2 : ‖y - ψ c - (b - φ c)‖ < ‖b - φ d‖) : SameLeadingTerm (b - φ d) (y - ψ d) := by
  right
  have h0 : 0 < ‖b - φ d‖ := (norm_nonneg _).trans_lt h2
  have e1 : y - ψ d - (b - φ d) = (y - ψ c - (b - φ c)) + (ψ (c - d) - φ (c - d)) := by
    simp only [map_sub]; ring
  rw [e1]
  refine norm_add_lt_of_lt h2 ((hP _).norm_sub_lt_of_norm_le h0 ?_)
  have e2 : φ (c - d) = -(b - φ c) + (b - φ d) := by simp only [map_sub]; ring
  rw [e2]
  exact norm_add_le_of_le (by rwa [norm_neg]) le_rfl

lemma exists_root_eval₂_sameLeadingTerm_sub [IsAlgClosed F] (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (g : K[X]) (hg : g.Monic) (b : F)
    (hb : g.eval₂ φ b = 0) (hr : ∀ c, b - φ c ≠ 0) :
    ∃ y, g.eval₂ ψ y = 0 ∧ ∀ c, SameLeadingTerm (b - φ c) (y - ψ c) := by
  have h1 : ∀ c, ∃ y, g.eval₂ ψ y = 0 ∧ SameLeadingTerm (b - φ c) (y - ψ c) := by
    intro c
    obtain ⟨y, hy, hy'⟩ := exists_root_sameLeadingTerm_of_coeff ((g.comp (X + C c)).map φ) ((g.comp (X + C c)).map ψ)
      ((hg.comp_X_add_C c).map ψ) (fun i => by simpa only [coeff_map] using hP _) (b - φ c)
      (by rw [eval_map, eval₂_comp]; simpa using hb)
    refine ⟨y + ψ c, ?_, by simpa using hy'⟩
    rw [eval_map, eval₂_comp] at hy
    simpa using hy
  by_contra hc
  push Not at hc
  choose! k hk using hc
  have hfin : {y | g.eval₂ ψ y = 0}.Finite := by
    have := (g.map ψ).finite_setOf_isRoot (hg.map ψ).ne_zero
    simpa [IsRoot, eval_map] using this
  have hne : {y | g.eval₂ ψ y = 0}.Nonempty := ⟨_, (h1 0).choose_spec.1⟩
  obtain ⟨t, -, ht⟩ := Set.exists_min_image _ (fun t => ‖b - φ (k t)‖) hfin hne
  obtain ⟨y, hy, hy'⟩ := h1 (k t)
  exact hk y hy (sameLeadingTerm_sub_of_norm_le φ ψ hP b y _ _ (ht y hy) ((hy'.norm_sub_lt (hr _)).trans_le (ht y hy)))

lemma exists_forall_sameLeadingTerm_sub (hS : SphericallyComplete F) (hP : ∀ x, SameLeadingTerm (φ x) (ψ x)) (b : F) (hr : ∀ c, b - φ c ≠ 0) :
    ∃ y, ∀ c, SameLeadingTerm (b - φ c) (y - ψ c) := by
  have hpos : ∀ c, 0 < ‖b - φ c‖ := fun c => norm_pos_iff.mpr (hr c)
  by_cases h : ∃ c, ∀ d, ‖b - φ c‖ ≤ ‖b - φ d‖
  · obtain ⟨c, hc⟩ := h
    exact ⟨ψ c + (b - φ c), fun d => sameLeadingTerm_sub_of_norm_le φ ψ hP b _ c d (hc d) (by simpa using hpos d)⟩
  push Not at h
  have key : ∀ c d, ‖b - φ c‖ ≤ ‖b - φ d‖ →
      (Metric.closedBall (ψ c + (b - φ c)) ‖b - φ c‖ ∩
        Metric.closedBall (ψ d + (b - φ d)) ‖b - φ d‖).Nonempty := by
    intro c d hcd
    refine ⟨ψ c + (b - φ c), Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
    have := (sameLeadingTerm_sub_of_norm_le φ ψ hP b (ψ c + (b - φ c)) c d hcd (by simpa using hpos d)).norm_sub_lt (hr d)
    rw [mem_closedBall_iff_norm, ← sub_sub]
    exact this.le
  obtain ⟨y, hy⟩ := hS (Set.range fun c => (ψ c + (b - φ c), ‖b - φ c‖)) (Set.range_nonempty _)
    (by
      rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
      rcases le_total ‖b - φ c‖ ‖b - φ d‖ with hcd | hcd
      · exact key c d hcd
      · rw [Set.inter_comm]; exact key d c hcd)
  refine ⟨y, fun d => ?_⟩
  obtain ⟨c, hc⟩ := h d
  refine sameLeadingTerm_sub_of_norm_le φ ψ hP b y c d hc.le (lt_of_le_of_lt ?_ hc)
  have := Set.mem_iInter₂.mp hy _ ⟨c, rfl⟩
  rwa [mem_closedBall_iff_norm, ← sub_sub] at this

lemma sameLeadingTerm_eval₂_of_forall_sub [IsAlgClosed F] (hP : ∀ x, SameLeadingTerm (φ x) (ψ x))
    (hmax : ∀ b y, (∀ p : K[X], SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y)) → ∃ c, φ c = b) (n : ℕ) :
    ∀ p : K[X], p.natDegree = n → ∀ b y, (∀ c, SameLeadingTerm (b - φ c) (y - ψ c)) →
      SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp b y hby
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_C_of_natDegree_eq_zero hp]
    simpa using hP _
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; omega
  have hg : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp0
  have hgd : (p * C p.leadingCoeff⁻¹).natDegree = n := by
    rw [natDegree_mul_leadingCoeff_inv _ hp0]; exact hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero φ p
    (natDegree_pos_iff_degree_pos.mp (hp ▸ hn)).ne'
  have hx' : (p * C p.leadingCoeff⁻¹).eval₂ φ x = 0 := by rw [eval₂_mul, hx, zero_mul]
  generalize p * C p.leadingCoeff⁻¹ = g at hg hgd hx'
  have hex : ∃ c, φ c = x := by
    by_contra hc
    push Not at hc
    obtain ⟨x', h1, h2⟩ := exists_root_eval₂_sameLeadingTerm_sub φ ψ hP g hg x hx' fun c h => hc c (sub_eq_zero.mp h).symm
    obtain ⟨c, h⟩ := hmax x x' fun q => by
      rw [← modByMonic_add_div q g, eval₂_add, eval₂_add, eval₂_mul, eval₂_mul, hx', h1,
        zero_mul, zero_mul, add_zero, add_zero]
      refine ih _ ?_ _ rfl _ _ h2
      rw [← hgd]
      apply natDegree_modByMonic_lt q hg
      rintro rfl
      simp at hgd; omega
    exact hc c h
  obtain ⟨c, rfl⟩ := hex
  rw [eval₂_at_apply, map_eq_zero] at hx
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rw [eval₂_mul, eval₂_mul]
  refine SameLeadingTerm.mul (by simpa using hby c) (ih _ ?_ q rfl _ _ hby)
  rw [natDegree_mul (X_sub_C_ne_zero c) (right_ne_zero_of_mul hp0), natDegree_X_sub_C] at hp
  omega

lemma surjective_of_sphericallyComplete [IsAlgClosed F] (hS : SphericallyComplete F) (hP : ∀ x, SameLeadingTerm (φ x) (ψ x))
    (hmax : ∀ b y, (∀ p : K[X], SameLeadingTerm (p.eval₂ φ b) (p.eval₂ ψ y)) → ∃ c, φ c = b) :
    Function.Surjective φ := by
  intro b
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := exists_forall_sameLeadingTerm_sub φ ψ hS hP b fun c h => hc c (sub_eq_zero.mp h).symm
  obtain ⟨c, h⟩ := hmax b y fun p => sameLeadingTerm_eval₂_of_forall_sub φ ψ hP hmax _ p rfl b y hy
  exact hc c h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LeadingTerms
