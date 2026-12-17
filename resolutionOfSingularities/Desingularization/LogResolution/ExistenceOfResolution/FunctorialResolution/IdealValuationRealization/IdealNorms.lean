import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_exp_neg_lt {b : ℝ} (hb : 0 < b) : ∃ M : ℕ, Real.exp (-(M : ℝ)) < b := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / b)
  refine ⟨M, ?_⟩
  have e1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hb]
  rw [one_div] at hM
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_of_forall_max_exp_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ M : ℕ, max a (Real.exp (-(M : ℝ))) = max b (Real.exp (-(M : ℝ)))) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_exp_neg_lt (lt_of_le_of_lt ha hab)
    have h1 := h M
    rw [max_eq_left hM.le] at h1
    have h2 : max a (Real.exp (-(M : ℝ))) < b := max_lt hab hM
    linarith
  · obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_exp_neg_lt (lt_of_le_of_lt hb hab)
    have h1 := h M
    rw [max_eq_left hM.le] at h1
    have h2 : max b (Real.exp (-(M : ℝ))) < a := max_lt hab hM
    linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exp_neg_min_eq_max (x y : ℝ) : Real.exp (-(min x y)) = max (Real.exp (-x)) (Real.exp (-y)) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (Real.exp_le_exp.2 (neg_le_neg h))]
  · rw [min_eq_right h, max_eq_right (Real.exp_le_exp.2 (neg_le_neg h))]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_max_mul_max_eq {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1) :
    max (max x e * max y e) e = max (x * y) e := by
  rcases le_total x e with h1 | h1 <;> rcases le_total y e with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  · rw [max_eq_left h1, max_eq_left h2]

variable {X : Scheme.{u}} {φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_bounds (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J : X.IdealSheafData) (M : ℕ) :
    0 ≤ φ (J, M) ∧ φ (J, M) ≤ M :=
  Set.mem_iInter.1 hφ.1.1.1 (J, M)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_eq_min (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J : X.IdealSheafData) {M M' : ℕ} (h : M ≤ M') :
    φ (J, M) = min (φ (J, M')) M := by
  have := hφ.1.1.2
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
  exact this J M M' h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_sup (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J J' : X.IdealSheafData) (M : ℕ) :
    φ (J ⊔ J', M) = min (φ (J, M)) (φ (J', M)) := by
  have := hφ.1.2
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
  exact this J J' M

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_mul (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J J' : X.IdealSheafData) (M : ℕ) :
    φ (J * J', M) = min (φ (J, M) + φ (J', M)) M := by
  have := hφ.2
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
  exact this J J' M

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ) (J : X.IdealSheafData) : ℝ :=
  ⨅ M : ℕ, Real.exp (-φ (J, M))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_bddBelow (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ) (J : X.IdealSheafData) :
    BddBelow (Set.range fun M : ℕ => Real.exp (-φ (J, M))) :=
  ⟨0, by rintro _ ⟨M, rfl⟩; exact (Real.exp_pos _).le⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ) (J : X.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J :=
  le_ciInf fun _ => (Real.exp_pos _).le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J : X.IdealSheafData) (M : ℕ) :
    max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J) (Real.exp (-(M : ℝ))) = Real.exp (-φ (J, M)) := by
  set a : ℕ → ℝ := fun M => Real.exp (-φ (J, M)) with ha
  have hlow : ∀ M : ℕ, Real.exp (-(M : ℝ)) ≤ a M := fun M =>
    Real.exp_le_exp.2 (neg_le_neg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_bounds hφ J M).2)
  have htr : ∀ M M' : ℕ, M ≤ M' → a M = max (a M') (Real.exp (-(M : ℝ))) := by
    intro M M' h
    simp only [ha]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_eq_min hφ J h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exp_neg_min_eq_max]
  apply le_antisymm
  · exact max_le (ciInf_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_bddBelow φ J) M) (hlow M)
  · by_contra hlt
    push Not at hlt
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J < a M := lt_of_le_of_lt (le_max_left _ _) hlt
    obtain ⟨M', hM'⟩ := exists_lt_of_ciInf_lt h1
    rcases le_total M' M with h | h
    · have e := htr M' M h
      have : a M ≤ a M' := e ▸ le_max_left _ _
      exact absurd hM' (not_lt.2 this)
    · have e := htr M M' h
      have : max (a M') (Real.exp (-(M : ℝ))) < a M :=
        max_lt hM' (lt_of_le_of_lt (le_max_right _ _) hlt)
      rw [← e] at this
      exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_eq_neg_log (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J : X.IdealSheafData) (M : ℕ) :
    φ (J, M) = -Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J) (Real.exp (-(M : ℝ)))) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ, Real.log_exp, neg_neg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J : X.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J ≤ 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ J 0
  have h0 : φ (J, 0) = 0 :=
    le_antisymm (by exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_bounds hφ J 0).2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_bounds hφ J 0).1
  rw [h0, neg_zero, Real.exp_zero] at this
  exact this ▸ le_max_left _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_sup (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J J' : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (J ⊔ J') = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J') := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_of_forall_max_exp_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) (le_max_of_le_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _))
  intro M
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_sup hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exp_neg_min_eq_max, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ]
  rw [max_max_max_comm, max_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mul (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (J J' : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (J * J') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J' := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_of_forall_max_exp_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) (mul_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _))
  intro M
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_mul hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exp_neg_min_eq_max, neg_add, Real.exp_add, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hφ]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_max_mul_max_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one hφ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one hφ _)
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simp))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mono (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) {J J' : X.IdealSheafData} (h : J ≤ J') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J' := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_sup hφ J J'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_max_left _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
