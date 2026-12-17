import Desingularization.WeakFactorization.Fans.MidpointRelations
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem primitiveProjection_eq_sum_insert_erase {γ : Finset (Fin (m + 1) → ℤ)} {b x : Fin (m + 1) → ℤ} {e : (Fin (m + 1) → ℤ) → ℚ}
    (hb : b ∈ γ) (hxγ : x ∉ γ) (hx : toRatVec (primitivePart (projInt x)) = ∑ w ∈ γ, e w • toRatVec (primitivePart (projInt w))) (heb : e b ≠ 0) :
    toRatVec (primitivePart (projInt b)) = ∑ w ∈ insert x (γ.erase b),
      (if w = x then (e b)⁻¹ else -(e w / e b)) • toRatVec (primitivePart (projInt w)) := by
  have h1 := Finset.add_sum_erase γ (fun w => e w • toRatVec (primitivePart (projInt w))) hb
  rw [Finset.sum_insert (fun h => hxγ (Finset.mem_of_mem_erase h)), if_pos rfl]
  have h2 : ∑ w ∈ γ.erase b, (if w = x then (e b)⁻¹ else -(e w / e b)) • toRatVec (primitivePart (projInt w))
      = ∑ w ∈ γ.erase b, (-(e b)⁻¹) • (e w • toRatVec (primitivePart (projInt w))) := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hwx : w ≠ x := fun h => hxγ (h ▸ Finset.mem_of_mem_erase hw)
    rw [if_neg hwx, smul_smul]
    congr 1
    field_simp
  rw [h2, ← Finset.smul_sum, hx, ← h1, smul_add, smul_smul, inv_mul_cancel₀ heb, one_smul, neg_smul, add_neg_cancel_right]

theorem projectionIndependent_insert_erase_iff {γ : Finset (Fin (m + 1) → ℤ)} {b x : Fin (m + 1) → ℤ} {e : (Fin (m + 1) → ℤ) → ℚ}
    (hb : b ∈ γ) (hxγ : x ∉ γ) (hx : toRatVec (primitivePart (projInt x)) = ∑ w ∈ γ, e w • toRatVec (primitivePart (projInt w))) (heb : e b ≠ 0) :
    ProjectionIndependent (insert x (γ.erase b)) ↔ ProjectionIndependent γ := by
  constructor
  · intro hI
    have hxm : x ∈ insert x (γ.erase b) := Finset.mem_insert_self _ _
    have key := projectionIndependent_insert_erase_of_coeff_ne_zero hI hxm
      (primitiveProjection_eq_sum_insert_erase hb hxγ hx heb) (by rw [if_pos rfl]; exact inv_ne_zero heb)
    have hxe : x ∉ γ.erase b := fun h => hxγ (Finset.mem_of_mem_erase h)
    rwa [Finset.erase_insert hxe, Finset.insert_erase hb] at key
  · intro hI
    exact projectionIndependent_insert_erase_of_coeff_ne_zero hI hb hx heb

theorem projectionMultiplicity_pos {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) : 0 < projectionMultiplicity σ := by
  unfold projectionMultiplicity
  rw [if_pos h]
  exact Nat.pos_of_ne_zero (relIndex_ne_zero_of_projectionIndependent h)

theorem projectionMultiplicity_eq_zero_of_not_independent {σ : Finset (Fin (m + 1) → ℤ)} (h : ¬ ProjectionIndependent σ) : projectionMultiplicity σ = 0 := by
  unfold projectionMultiplicity
  rw [if_neg h]

theorem projectionMultiplicity_le_maxSubsetMultiplicity {σ κ : Finset (Fin (m + 1) → ℤ)} (h : σ ⊆ κ) : projectionMultiplicity σ ≤ maxSubsetMultiplicity κ := by
  exact Finset.le_sup (f := projectionMultiplicity) (Finset.mem_powerset.2 h)

theorem maxSubsetMultiplicity_le_projectionMultiplicity {ζ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent ζ) : maxSubsetMultiplicity ζ ≤ projectionMultiplicity ζ := by
  refine Finset.sup_le (fun σ hσ => ?_)
  exact multiplicity_monotone m σ ζ (Finset.mem_powerset.1 hσ) h

structure MidpointCentreData (κ τ : Finset (Fin (m + 1) → ℤ)) (v : Fin (m + 1) → ℤ) (a : (Fin (m + 1) → ℤ) → ℚ) (s : ℚ) :
    Prop where
  linearIndependent : LinearIndependent ℚ (fun w : (κ : Set (Fin (m + 1) → ℤ)) => toRatVec (w : Fin (m + 1) → ℤ))
  projection_ne_zero : ∀ w ∈ κ, projInt w ≠ 0
  face_subset : τ ⊆ κ
  coeff_pos_lt_one : ∀ w ∈ τ, 0 < a w ∧ a w < 1
  scale_pos : 0 < s
  scale_le_one : s ≤ 1
  centre_eq_sum : toRatVec (primitivePart (projInt v)) = ∑ w ∈ τ, (s * a w) • toRatVec (primitivePart (projInt w))
  centre_not_mem : v ∉ κ
  projection_centre_ne_zero : projInt v ≠ 0
  face_projectionIndependent : ProjectionIndependent τ

section
variable {κ τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} {a : (Fin (m + 1) → ℤ) → ℚ} {s : ℚ}

theorem MidpointCentreData.centre_eq_sum_of_subset (D : MidpointCentreData κ τ v a s) {γ : Finset (Fin (m + 1) → ℤ)} (h : τ ⊆ γ) :
    toRatVec (primitivePart (projInt v)) = ∑ w ∈ γ, (if w ∈ τ then s * a w else 0) • toRatVec (primitivePart (projInt w)) := by
  exact D.centre_eq_sum.trans (sum_eq_sum_ite_of_subset h (fun w => s * a w) _)

theorem MidpointCentreData.coeff_ne_zero (D : MidpointCentreData κ τ v a s) {u : Fin (m + 1) → ℤ} (hu : u ∈ τ) :
    (if u ∈ τ then s * a u else 0) ≠ 0 := by
  rw [if_pos hu]
  exact mul_ne_zero D.scale_pos.ne' (D.coeff_pos_lt_one u hu).1.ne'

theorem MidpointCentreData.insert_erase_independent (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) (hκi : ProjectionIndependent κ)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ τ) :
    ProjectionIndependent (insert v (κ.erase u)) ∧ (projectionMultiplicity (insert v (κ.erase u)) : ℚ) = s * a u * projectionMultiplicity κ := by
  have huκ : u ∈ κ := D.face_subset hu
  have hc := D.centre_eq_sum_of_subset D.face_subset
  have hI : ProjectionIndependent (insert v (κ.erase u)) :=
    projectionIndependent_insert_erase_of_coeff_ne_zero hκi huκ hc (D.coeff_ne_zero hu)
  refine ⟨hI, ?_⟩
  rw [hR m κ u v _ hκi huκ D.centre_not_mem hI hc, if_pos hu,
    abs_of_pos (mul_pos D.scale_pos (D.coeff_pos_lt_one u hu).1)]

theorem MidpointCentreData.multiplicity_formula (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) {r : (Fin (m + 1) → ℤ) → ℚ}
    (hr : ∑ w ∈ κ, r w • toRatVec (primitivePart (projInt w)) = 0) {x y : Fin (m + 1) → ℤ} (hx : x ∈ τ) (hy : y ∈ τ)
    (hxy : x ≠ y) (hry : r y ≠ 0) (hT : ProjectionIndependent (insert v ((κ.erase y).erase x))) :
    ProjectionIndependent (κ.erase y) ∧ (projectionMultiplicity (insert v ((κ.erase y).erase x)) : ℚ) =
      s * |a x - a y * r x / r y| * projectionMultiplicity (κ.erase y) := by
  have hyκ : y ∈ κ := D.face_subset hy
  have hxκ : x ∈ κ := D.face_subset hx
  have hIy : ProjectionIndependent (κ.erase y) :=
    projectionIndependent_erase_of_relation D.linearIndependent D.projection_ne_zero hr hyκ hry
  refine ⟨hIy, ?_⟩
  set P : (Fin (m + 1) → ℤ) → Fin m → ℚ := fun w => toRatVec (primitivePart (projInt w)) with hP
  set c : (Fin (m + 1) → ℤ) → ℚ := fun w => if w ∈ τ then s * a w else 0 with hcdef
  have hc : P v = ∑ w ∈ κ, c w • P w := D.centre_eq_sum_of_subset D.face_subset
  have hr' := Finset.add_sum_erase κ (fun w => r w • P w) hyκ
  have hc' := Finset.add_sum_erase κ (fun w => c w • P w) hyκ
  rw [hr] at hr'
  have hPy : c y • P y = -((c y / r y) • ∑ w ∈ κ.erase y, r w • P w) := by
    have : r y • P y = -∑ w ∈ κ.erase y, r w • P w := eq_neg_of_add_eq_zero_left hr'
    calc c y • P y = (c y / r y) • (r y • P y) := by rw [smul_smul, div_mul_cancel₀ _ hry]
      _ = _ := by rw [this, smul_neg]
  have hnew : P v = ∑ w ∈ κ.erase y, (c w - c y * r w / r y) • P w := by
    have : ∀ w ∈ κ.erase y, (c w - c y * r w / r y) • P w = c w • P w - (c y / r y) • (r w • P w) := by
      intro w _
      rw [sub_smul, smul_smul, mul_div_right_comm]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, ← hc', hPy]
    abel
  have hvy : v ∉ κ.erase y := fun h => D.centre_not_mem (Finset.mem_of_mem_erase h)
  have hxy' : x ∈ κ.erase y := Finset.mem_erase.2 ⟨hxy, hxκ⟩
  rw [hR m (κ.erase y) x v _ hIy hxy' hvy hT hnew]
  simp only [hcdef, if_pos hx, if_pos hy]
  have : s * a x - s * a y * r x / r y = s * (a x - a y * r x / r y) := by ring
  rw [this, abs_mul, abs_of_pos D.scale_pos]

end

theorem codefinite_arithmetic_bound {A B ru rw s P1 P2 h V : ℚ} (hA : 0 < A) (hA1 : A < 1) (hB : 0 < B) (hB1 : B < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hsg : 0 ≤ ru * rw) (hnz : ru ≠ 0 ∨ rw ≠ 0)
    (hP1 : rw ≠ 0 → 0 < P1 ∧ P1 ≤ h) (hP2 : ru ≠ 0 → 0 < P2 ∧ P2 ≤ h)
    (h1 : rw ≠ 0 → V = s * |A - B * ru / rw| * P1) (h2 : ru ≠ 0 → V = s * |B - A * rw / ru| * P2) : V < h := by
  have aux : ∀ {X P : ℚ}, 0 ≤ X → X < 1 → 0 < P → P ≤ h → s * X * P < h := by
    intro X P hX0 hX hP hPh
    have e1 : s * X < 1 := by nlinarith
    have e2 : s * X * P < P := by nlinarith
    linarith
  by_cases hrw : rw = 0
  · have hru : ru ≠ 0 := hnz.resolve_right (fun h' => h' hrw)
    obtain ⟨hP2p, hP2h⟩ := hP2 hru
    rw [h2 hru, hrw, mul_zero, zero_div, sub_zero]
    exact aux (abs_nonneg _) (by rw [abs_of_pos hB]; exact hB1) hP2p hP2h
  by_cases hru : ru = 0
  · obtain ⟨hP1p, hP1h⟩ := hP1 hrw
    rw [h1 hrw, hru, mul_zero, zero_div, sub_zero]
    exact aux (abs_nonneg _) (by rw [abs_of_pos hA]; exact hA1) hP1p hP1h
  have hprod : 0 < ru * rw := lt_of_le_of_ne hsg (Ne.symm (mul_ne_zero hru hrw))
  have hp : 0 < ru / rw := by
    rw [← mul_div_mul_right ru rw hrw]; exact div_pos hprod (mul_self_pos.2 hrw)
  have hq : 0 < rw / ru := by
    rw [← mul_div_mul_right rw ru hru, mul_comm rw ru]; exact div_pos hprod (mul_self_pos.2 hru)
  have hpq : ru / rw * (rw / ru) = 1 := by
    rw [div_mul_div_comm, mul_comm ru rw, div_self (mul_ne_zero hrw hru)]
  rcases le_total (ru / rw) 1 with hp1 | hp1
  · obtain ⟨hP1p, hP1h⟩ := hP1 hrw
    rw [h1 hrw, mul_div_assoc]
    have hBp : 0 < B * (ru / rw) := mul_pos hB hp
    have hBp1 : B * (ru / rw) ≤ B := mul_le_of_le_one_right hB.le hp1
    exact aux (abs_nonneg _) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) hP1p hP1h
  · obtain ⟨hP2p, hP2h⟩ := hP2 hru
    have hq1 : rw / ru ≤ 1 := by nlinarith
    rw [h2 hru, mul_div_assoc]
    have hAq : 0 < A * (rw / ru) := mul_pos hA hq
    have hAq1 : A * (rw / ru) ≤ A := mul_le_of_le_one_right hA.le hq1
    exact aux (abs_nonneg _) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) hP2p hP2h

end Desingularization.WeakFactorization.Fans
