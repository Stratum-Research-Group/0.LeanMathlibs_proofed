import Desingularization.SemistableReduction.StableCharts.UnitTimesMonomialEstimates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace UnitBallLifting
namespace UnitTimesMonomial
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mul_prod_pow_neg_toNat_eq_prod_pow_toNat {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (c : Fin r → ℤ) (f : S) (hf : (f : Ω) = ∏ j, x j ^ c j) :
    f * ∏ j, (⟨x j, hxS j⟩ : S) ^ (-c j).toNat = ∏ j, (⟨x j, hxS j⟩ : S) ^ (c j).toNat := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hf]
  have hc : ∀ j, x j ^ c j = x j ^ (c j).toNat / x j ^ (-c j).toNat := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]; congr 1; omega
  rw [Finset.prod_congr rfl fun j _ => hc j, Finset.prod_div_distrib, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)

theorem norm_map_eq_norm_of_eq_prod_zpow {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (π : S →ₐ[k] Ω) (hxn : ∀ j, ‖π ⟨x j, hxS j⟩‖ = ‖x j‖) (c : Fin r → ℤ) (f : S)
    (hf : (f : Ω) = ∏ j, x j ^ c j) : ‖π f‖ = ‖(f : Ω)‖ := by
  have hd := mul_prod_pow_neg_toNat_eq_prod_pow_toNat x hxS hx0 c f hf
  have h1 := congrArg (fun t => ‖π t‖) hd
  have h2 := congrArg (fun t : S => ‖(t : Ω)‖) hd
  simp only [map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hxn] at h1
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, norm_mul,
    norm_prod, norm_pow] at h2
  have hne : ∏ j, ‖x j‖ ^ (-c j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 j))
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem norm_map_sub_map_lt_of_eq_prod_zpow {S : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (π π' : S →ₐ[k] Ω) (hrc : ∀ j, ‖π' ⟨x j, hxS j⟩ - π ⟨x j, hxS j⟩‖ < ‖π ⟨x j, hxS j⟩‖) (c : Fin r → ℤ)
    (f : S) (hf : (f : Ω) = ∏ j, x j ^ c j) : ‖π' f - π f‖ < ‖π f‖ := by
  have hd := mul_prod_pow_neg_toNat_eq_prod_pow_toNat x hxS hx0 c f hf
  have h1 := congrArg π hd
  have h2 := congrArg π' hd
  rw [map_mul] at h1 h2
  refine norm_sub_lt_norm_of_mul_eq ?_ ?_ h1 h2
  · rw [map_prod, map_prod]
    exact norm_prod_sub_prod_lt_norm_prod _ _ _ fun j _ => by rw [map_pow, map_pow]; exact norm_pow_sub_pow_lt_norm_pow (hrc j) _
  · rw [map_prod, map_prod]
    exact norm_prod_sub_prod_lt_norm_prod _ _ _ fun j _ => by rw [map_pow, map_pow]; exact norm_pow_sub_pow_lt_norm_pow (hrc j) _

theorem norm_map_eq_one_of_inv_mem {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hb : ∀ f, ‖π f‖ ≤ 1) (e : S) (he : (e : Ω) ≠ 0)
    (hinv : (e : Ω)⁻¹ ∈ S) : ‖π e‖ = 1 := by
  have hm : e * ⟨(e : Ω)⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [he])
  have h := congrArg (fun t => ‖π t‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h1 := hb e
  have h2 := hb ⟨_, hinv⟩
  have h0 := norm_nonneg (π e)
  have h0' := norm_nonneg (π ⟨_, hinv⟩)
  refine le_antisymm h1 ?_
  nlinarith

def closeSubalgebra {S : Subalgebra k Ω} (π π' : S →ₐ[k] Ω) (hb : ∀ f, ‖π f‖ ≤ 1) (hb' : ∀ f, ‖π' f‖ ≤ 1) :
    Subalgebra k Ω where
  carrier := {z | ∃ hz : z ∈ S, ‖π' ⟨z, hz⟩ - π ⟨z, hz⟩‖ < 1}
  mul_mem' := by
    rintro y z ⟨hy, h1⟩ ⟨hz, h2⟩
    refine ⟨S.mul_mem hy hz, ?_⟩
    have e1 : (⟨y * z, S.mul_mem hy hz⟩ : S) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [e1, map_mul, map_mul]
    have e : π' ⟨y, hy⟩ * π' ⟨z, hz⟩ - π ⟨y, hy⟩ * π ⟨z, hz⟩ =
        π' ⟨y, hy⟩ * (π' ⟨z, hz⟩ - π ⟨z, hz⟩) + (π' ⟨y, hy⟩ - π ⟨y, hy⟩) * π ⟨z, hz⟩ := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb' _)) h2
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb _)) h1
  add_mem' := by
    rintro y z ⟨hy, h1⟩ ⟨hz, h2⟩
    refine ⟨S.add_mem hy hz, ?_⟩
    have e1 : (⟨y + z, S.add_mem hy hz⟩ : S) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e1, map_add, map_add]
    have e : π' ⟨y, hy⟩ + π' ⟨z, hz⟩ - (π ⟨y, hy⟩ + π ⟨z, hz⟩) =
        (π' ⟨y, hy⟩ - π ⟨y, hy⟩) + (π' ⟨z, hz⟩ - π ⟨z, hz⟩) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
  algebraMap_mem' c := by
    refine ⟨S.algebraMap_mem c, ?_⟩
    have e : (⟨algebraMap k Ω c, S.algebraMap_mem c⟩ : S) = algebraMap k S c := Subtype.ext (by simp)
    rw [e, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero]; exact one_pos

theorem mem_closeSubalgebra_of_mem_centerSubalgebra {S : Subalgebra k Ω} (hinv : ∀ e ∈ S, ‖e‖ = 1 → e⁻¹ ∈ S) (π π' : S →ₐ[k] Ω)
    (hb : ∀ f, ‖π f‖ ≤ 1) (hb' : ∀ f, ‖π' f‖ ≤ 1) :
    ∀ z ∈ localizationAtCenterSubalgebra (normValuation Ω) (closeSubalgebra π π' hb hb'), z ∈ closeSubalgebra π π' hb hb' := by
  rintro _ ⟨g, ⟨hgS, hg⟩, h, ⟨hhS, hh⟩, h1, rfl⟩
  have h1' : ‖h‖ = 1 := congrArg NNReal.toReal h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1'; exact zero_ne_one h1'
  have hi := hinv h hhS h1'
  have hzS : g / h ∈ S := by rw [div_eq_mul_inv]; exact S.mul_mem hgS hi
  refine ⟨hzS, ?_⟩
  have hZ : (⟨g / h, hzS⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ := Subtype.ext (by simp [div_mul_cancel₀ _ h0])
  have hH' : ‖π' ⟨h, hhS⟩‖ = 1 := norm_map_eq_one_of_inv_mem π' hb' ⟨h, hhS⟩ h0 hi
  have e1 := congrArg π hZ
  have e2 := congrArg π' hZ
  rw [map_mul] at e1 e2
  have hH'0 : π' ⟨h, hhS⟩ ≠ 0 := by intro h0; rw [h0, norm_zero] at hH'; exact zero_ne_one hH'
  have e : π' ⟨g / h, hzS⟩ - π ⟨g / h, hzS⟩ = ((π' ⟨g, hgS⟩ - π ⟨g, hgS⟩) -
      π ⟨g / h, hzS⟩ * (π' ⟨h, hhS⟩ - π ⟨h, hhS⟩)) / π' ⟨h, hhS⟩ := by
    rw [← e1, ← e2]; field_simp; ring
  rw [e, norm_div, hH', div_one, sub_eq_add_neg]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hg ?_)
  rw [norm_neg, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb _)) hh

end
end UnitTimesMonomial
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
