import Foliation.Curves.Local.Derivations.HenselLocalMapRoots

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra k B]
variable {S : Subalgebra k Ω}

def IsHenselRootMinpoly (S : Subalgebra k Ω) (η : Ω) : Prop :=
  IsIntegral S η ∧ ‖η‖ < 1 ∧ ‖(((minpoly S η).coeff 1 : S) : Ω)‖ = 1

theorem norm_minpoly_coeff_zero_lt_one (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω} (hη : ‖η‖ < 1) :
    ‖(((minpoly S η).coeff 0 : S) : Ω)‖ < 1 := by
  have hc : ∀ i, ‖((minpoly S η).map (algebraMap S Ω)).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact hS _ ((minpoly S η).coeff i).2
  have := norm_coeff_zero_lt_one_of_root _ hc hη ((isRoot_map_algebraMap_iff _ η).2 (minpoly.aeval S η))
  rwa [coeff_map] at this

theorem IsHenselRoot.isHenselRootMinpoly (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) {η : Ω} (h : IsHenselRoot S η) :
    IsHenselRootMinpoly S η := by
  obtain ⟨hη, G, hG, hGr, hGc⟩ := h
  have hint : IsIntegral S η := ⟨G, hG, by rw [← aeval_def]; exact hGr⟩
  refine ⟨hint, hη, ?_⟩
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint hGr
  have hf0 := norm_minpoly_coeff_zero_lt_one hS (S := S) hη
  have hc1 : G.coeff 1 = (minpoly S η).coeff 0 * h.coeff 1 + (minpoly S η).coeff 1 * h.coeff 0 := by
    rw [hh]; simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  have e : ((G.coeff 1 : S) : Ω) = (((minpoly S η).coeff 0 : S) : Ω) * ((h.coeff 1 : S) : Ω) +
      (((minpoly S η).coeff 1 : S) : Ω) * ((h.coeff 0 : S) : Ω) := by
    rw [hc1, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
  have ha : ‖(((minpoly S η).coeff 0 : S) : Ω) * ((h.coeff 1 : S) : Ω)‖ < 1 := by
    rw [norm_mul]
    calc _ ≤ ‖(((minpoly S η).coeff 0 : S) : Ω)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hS _ (h.coeff 1).2) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hf0
  have hb : ‖(((minpoly S η).coeff 1 : S) : Ω) * ((h.coeff 0 : S) : Ω)‖ = 1 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (hS _ ((minpoly S η).coeff 1).2) (norm_nonneg _) (hS _ (h.coeff 0).2)
    · have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hlt)
      rw [← e, hGc] at this
      exact lt_irrefl _ this
  rw [norm_mul] at hb
  refine le_antisymm (hS _ ((minpoly S η).coeff 1).2) ?_
  calc (1 : ℝ) = _ := hb.symm
    _ ≤ ‖(((minpoly S η).coeff 1 : S) : Ω)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hS _ (h.coeff 0).2) (norm_nonneg _)
    _ = _ := mul_one _

variable (φ : S →ₐ[k] B)

noncomputable def rootInTarget (η : Ω) : B := by
  classical exact if h : ∃ b, b ∈ maximalIdeal B ∧ mapEval φ b (minpoly S η) = 0 then h.choose else 0

noncomputable def localizationLift (η x : Ω) : B := by
  classical
  exact if h : (∃ P Q : Polynomial S, ‖aeval η Q‖ = 1 ∧ x = aeval η P / aeval η Q) then (mapEval φ (rootInTarget φ η) h.choose * Ring.inverse (mapEval φ (rootInTarget φ η) h.choose_spec.choose)) else 0

def IsRingLikeExtension (χ : Ω → B) (A : Set Ω) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, χ (x + y) = χ x + χ y) ∧ (∀ x ∈ A, ∀ y ∈ A, χ (x * y) = χ x * χ y) ∧
    ∀ s : S, χ s = φ s

variable {φ}

theorem rootInTarget_spec [HenselianLocalRing B] (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω}
    (h : IsHenselRootMinpoly S η) : rootInTarget φ η ∈ maximalIdeal B ∧ mapEval φ (rootInTarget φ η) (minpoly S η) = 0 := by
  have hex := exists_root_mapEval_of_monic_hensel hφ (minpoly S η) (minpoly.monic h.1)
    (norm_minpoly_coeff_zero_lt_one hS h.2.1) h.2.2
  unfold rootInTarget; rw [dif_pos hex]; exact hex.choose_spec

theorem mapEval_mul (b : B) (P Q : Polynomial S) : mapEval φ b (P * Q) = mapEval φ b P * mapEval φ b Q := eval₂_mul _ _
theorem mapEval_add (b : B) (P Q : Polynomial S) : mapEval φ b (P + Q) = mapEval φ b P + mapEval φ b Q := eval₂_add _ _
theorem mapEval_sub (b : B) (P Q : Polynomial S) : mapEval φ b (P - Q) = mapEval φ b P - mapEval φ b Q := eval₂_sub _
theorem mapEval_C (b : B) (s : S) : mapEval φ b (C s) = φ s := eval₂_C _ _
theorem mapEval_one (b : B) : mapEval φ b (1 : Polynomial S) = 1 := eval₂_one _ _

theorem ne_zero_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

theorem localizationLift_eq_div [HenselianLocalRing B] (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSn : IsIntegrallyClosed S) {η : Ω} (hη : IsHenselRootMinpoly S η) {x : Ω} {P Q : Polynomial S} (hQ : ‖aeval η Q‖ = 1)
    (hx : x = aeval η P / aeval η Q) :
    localizationLift φ η x = mapEval φ (rootInTarget φ η) P * Ring.inverse (mapEval φ (rootInTarget φ η) Q) := by
  have hex : ∃ P Q : Polynomial S, ‖aeval η Q‖ = 1 ∧ x = aeval η P / aeval η Q := ⟨P, Q, hQ, hx⟩
  unfold localizationLift; rw [dif_pos hex]
  obtain ⟨hQ0, hx0⟩ := hex.choose_spec.choose_spec
  obtain ⟨hbm, hbr⟩ := rootInTarget_spec hφ hS hη
  have e : aeval η P / aeval η Q = aeval η hex.choose / aeval η hex.choose_spec.choose :=
    hx.symm.trans hx0
  rw [div_eq_div_iff (ne_zero_of_norm_eq_one hQ) (ne_zero_of_norm_eq_one hQ0)] at e
  have hcross : aeval η (hex.choose * Q - P * hex.choose_spec.choose) = 0 := by
    rw [_root_.map_sub, _root_.map_mul, _root_.map_mul]; linear_combination -e
  have hker : mapEval φ (rootInTarget φ η) (hex.choose * Q - P * hex.choose_spec.choose) = 0 := by
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hη.1 hcross
    rw [hg, mapEval_mul, hbr, zero_mul]
  replace hker : mapEval φ (rootInTarget φ η) hex.choose * mapEval φ (rootInTarget φ η) Q -
      mapEval φ (rootInTarget φ η) P * mapEval φ (rootInTarget φ η) hex.choose_spec.choose = 0 := by
    rwa [mapEval_sub, mapEval_mul, mapEval_mul] at hker
  have h1 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm hQ0)
  have h2 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm hQ)
  set a0 := mapEval φ (rootInTarget φ η) hex.choose
  set q0 := mapEval φ (rootInTarget φ η) hex.choose_spec.choose
  set a := mapEval φ (rootInTarget φ η) P
  set q := mapEval φ (rootInTarget φ η) Q
  linear_combination (Ring.inverse q * Ring.inverse q0) * hker - (a0 * Ring.inverse q0) * h2 +
    (a * Ring.inverse q) * h1

end Foliation.Curves.Local.Derivations
