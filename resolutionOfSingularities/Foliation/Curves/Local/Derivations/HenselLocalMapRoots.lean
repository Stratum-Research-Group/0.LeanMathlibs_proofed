import Foliation.Curves.Local.Derivations.HenselisationNormalForm

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra k B]
variable {S : Subalgebra k Ω} (φ : S →ₐ[k] B)

noncomputable abbrev mapEval (b : B) (P : Polynomial S) : B := P.eval₂ φ.toRingHom b

def MapIsLocal : Prop := ∀ s : S, (‖(s : Ω)‖ < 1 → φ s ∈ maximalIdeal B) ∧
  (‖(s : Ω)‖ = 1 → IsUnit (φ s))

theorem isUnit_iff_notMem_maximalIdeal_of_local (x : B) : IsUnit x ↔ x ∉ maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mapEval_sub_coeff_zero_mem_maximalIdeal {b : B} (hb : b ∈ maximalIdeal B) (P : Polynomial S) :
    mapEval φ b P - φ (P.coeff 0) ∈ maximalIdeal B := by
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub b 0 (P.map φ.toRingHom)
  have e1 : mapEval φ b P = eval b (P.map φ.toRingHom) := by rw [eval_map]
  have e2 : φ (P.coeff 0) = eval 0 (P.map φ.toRingHom) := by
    rw [← coeff_zero_eq_eval_zero, coeff_map]; rfl
  rw [e1, e2, hz, sub_zero]
  exact Ideal.mul_mem_right _ _ hb

theorem norm_aeval_sub_coeff_zero_lt_one (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω} (hη : ‖η‖ < 1) (P : Polynomial S) :
    ‖aeval η P - ((P.coeff 0 : S) : Ω)‖ < 1 := by
  set P' := P.map (algebraMap S Ω)
  have hc : ∀ i, ‖P'.coeff i‖ ≤ 1 := fun i => by rw [coeff_map]; exact hS _ (P.coeff i).2
  have e := congrArg (eval η) (X_mul_divX_add P')
  rw [eval_add, eval_mul, eval_X, eval_C, eval_map_algebraMap] at e
  have e' : aeval η P - ((P.coeff 0 : S) : Ω) = η * eval η (divX P') := by
    rw [← e]; simp [P', coeff_map]
  rw [e', norm_mul]
  have : ‖eval η (divX P')‖ ≤ 1 := norm_eval_le_one_of_norm_coeff_le_one _ (fun i => by rw [coeff_divX]; exact hc _) hη.le
  calc ‖η‖ * ‖eval η (divX P')‖ ≤ ‖η‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hη

theorem mapEval_isUnit_of_norm_aeval_eq_one {φ : S →ₐ[k] B} (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω}
    (hη : ‖η‖ < 1) {b : B} (hb : b ∈ maximalIdeal B) {P : Polynomial S} (hP : ‖aeval η P‖ = 1) :
    IsUnit (mapEval φ b P) := by
  have h0 : ‖((P.coeff 0 : S) : Ω)‖ = 1 := by
    have hd := norm_aeval_sub_coeff_zero_lt_one hS hη P
    have e : ((P.coeff 0 : S) : Ω) = aeval η P + -(aeval η P - ((P.coeff 0 : S) : Ω)) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hP, norm_neg]; exact hd.ne'),
      hP, norm_neg]
    exact max_eq_left hd.le
  have hu := (hφ _).2 h0
  rw [isUnit_iff_notMem_maximalIdeal_of_local] at hu ⊢
  intro hm
  apply hu
  have := sub_mem hm (mapEval_sub_coeff_zero_mem_maximalIdeal φ hb P)
  rwa [sub_sub_cancel] at this

theorem mapEval_mem_maximalIdeal_of_norm_aeval_lt_one {φ : S →ₐ[k] B} (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω}
    (hη : ‖η‖ < 1) {b : B} (hb : b ∈ maximalIdeal B) {P : Polynomial S} (hP : ‖aeval η P‖ < 1) :
    mapEval φ b P ∈ maximalIdeal B := by
  have h0 : ‖((P.coeff 0 : S) : Ω)‖ < 1 := by
    have hd := norm_aeval_sub_coeff_zero_lt_one hS hη P
    have e : ((P.coeff 0 : S) : Ω) = aeval η P + -(aeval η P - ((P.coeff 0 : S) : Ω)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP (by rwa [norm_neg]))
  have := add_mem (mapEval_sub_coeff_zero_mem_maximalIdeal φ hb P) ((hφ _).1 h0)
  rwa [sub_add_cancel] at this

theorem exists_root_mapEval_of_monic_hensel [HenselianLocalRing B] {φ : S →ₐ[k] B} (hφ : MapIsLocal φ) (f : Polynomial S)
    (hf : f.Monic) (h0 : ‖((f.coeff 0 : S) : Ω)‖ < 1) (h1 : ‖((f.coeff 1 : S) : Ω)‖ = 1) :
    ∃ b, b ∈ maximalIdeal B ∧ mapEval φ b f = 0 := by
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian (f.map φ.toRingHom) (hf.map _) 0
    (by rw [← coeff_zero_eq_eval_zero, coeff_map]; exact (hφ _).1 h0)
    (by rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map]; simpa using (hφ _).2 h1)
  exact ⟨a, by simpa using ham, by rw [mapEval, ← eval_map]; exact ha⟩

theorem root_mapEval_unique {φ : S →ₐ[k] B} (hφ : MapIsLocal φ) (f : Polynomial S)
    (h1 : ‖((f.coeff 1 : S) : Ω)‖ = 1) {a a' : B} (ha : a ∈ maximalIdeal B)
    (ha' : a' ∈ maximalIdeal B) (hr : mapEval φ a f = 0) (hr' : mapEval φ a' f = 0) : a = a' := by
  set F := f.map φ.toRingHom
  obtain ⟨c, hc⟩ := binomExpansion F a (a' - a)
  rw [add_sub_cancel] at hc
  have hr0 : F.eval a = 0 := by rw [eval_map]; exact hr
  have hr0' : F.eval a' = 0 := by rw [eval_map]; exact hr'
  have hu0 : IsUnit (F.derivative.eval 0) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map]; simpa using (hφ _).2 h1
  have hda : F.derivative.eval a - F.derivative.eval 0 ∈ maximalIdeal B := by
    obtain ⟨z, hz⟩ := sub_dvd_eval_sub a 0 F.derivative
    rw [hz, sub_zero]; exact Ideal.mul_mem_right _ _ ha
  have hd : a' - a ∈ maximalIdeal B := sub_mem ha' ha
  have hu : IsUnit (F.derivative.eval a + c * (a' - a)) := by
    rw [isUnit_iff_notMem_maximalIdeal_of_local] at hu0 ⊢
    intro hm
    apply hu0
    have e : F.derivative.eval 0 = (F.derivative.eval a + c * (a' - a)) -
        (F.derivative.eval a - F.derivative.eval 0) - c * (a' - a) := by ring
    rw [e]
    exact sub_mem (sub_mem hm hda) (Ideal.mul_mem_left _ _ hd)
  have h2 : (a' - a) * (F.derivative.eval a + c * (a' - a)) = 0 := by
    linear_combination -hc + hr0' - hr0
  have := (hu.mul_left_eq_zero).1 h2
  exact (sub_eq_zero.1 this).symm

end Foliation.Curves.Local.Derivations
