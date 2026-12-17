import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.TropicalValues
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue {W : Scheme.{u}} (φ : W.IdealSheafData → ENNReal) (U : W.affineOpens) (s : Γ(W, U.1)) : ENNReal :=
  φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal U (Ideal.span {s}))

section
variable {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) {c : W}
  (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) (U : W.affineOpens) (hcU : c ∈ U.1)
include hφ hc hcU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_mul (s s' : Γ(W, U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (s * s') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  rw [← hφ.2]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_ideal_eq hφ hc U hcU
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal,
    Ideal.span_singleton_mul_span_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.min_le_tropicalValue_add (s s' : Γ(W, U.1)) : min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s') ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (s + s') := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  rw [← hφ.1]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_anti_of_ideal_le hφ hc U hcU
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal,
    Ideal.span_singleton_le_iff_mem]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

omit hφ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_ne_zero_iff (s : Γ(W, U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s ≠ 0 ↔ c ∉ W.basicOpen s := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.mem_support_extendIdeal_span U s hcU]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U 1 = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_ideal_eq hφ hc U hcU (K' := ⊤) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, Ideal.span_singleton_one]; rfl)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_top hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_neg (s : Γ(W, U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (-s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (-1) = 0 := by
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_mul hφ hc U hcU (-1) (-1)
    rw [neg_one_mul, neg_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_one hφ hc U hcU] at e
    exact (add_eq_zero.mp e.symm).1
  rw [← neg_one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_mul hφ hc U hcU, h1, zero_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_inf_of_span (hbot : φ ⊥ = ⊤) {K : W.IdealSheafData} (S : Finset Γ(W, U.1))
    (hS : K.ideal U = Ideal.span (S : Set Γ(W, U.1))) : φ K = S.inf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U) := by
  classical
  have key : ∀ T : Finset Γ(W, U.1), (T.sup fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal U (Ideal.span {s})).ideal U = Ideal.span (T : Set _) ∧
      φ (T.sup fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal U (Ideal.span {s})) = T.inf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · refine ⟨?_, ?_⟩
      · rw [Finset.sup_empty, Finset.coe_empty, Ideal.span_empty]; rfl
      · rw [Finset.sup_empty, Finset.inf_empty]; exact hbot
    · intro a T _ ih
      rw [Finset.sup_insert, Finset.inf_insert, Finset.coe_insert, Ideal.span_insert,
        Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, ih.1, hφ.1, ih.2]
      exact ⟨rfl, rfl⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_ideal_eq hφ hc U hcU (hS.trans (key S).1.symm), (key S).2]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_eq_top_iff {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} {w : W}
    (hw : ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support) (U : W.affineOpens) (hwU : w ∈ U.1) (s : Γ(W, U.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s = ⊤ ↔ w ∉ W.basicOpen s := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  rw [hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.mem_support_extendIdeal_span U s hwU]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_eq_of_sub {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) {c w : W}
    (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) (hw : ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support)
    (U : W.affineOpens) (hcU : c ∈ U.1) (hwU : w ∈ U.1) (s s' : Γ(W, U.1)) (h : w ∉ W.basicOpen (s - s')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s' := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (s - s') = ⊤ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_eq_top_iff hw U hwU _).mpr h
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (s' - s) = ⊤ := by rw [← neg_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_neg hφ hc U hcU, h1]
  apply le_antisymm
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.min_le_tropicalValue_add hφ hc U hcU s (s' - s)
    rw [h2, min_top_right, add_sub_cancel] at this
    exact this
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.min_le_tropicalValue_add hφ hc U hcU s' (s - s')
    rw [h1, min_top_right, add_sub_cancel] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.TropicalValues
