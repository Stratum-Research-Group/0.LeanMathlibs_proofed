import Desingularization.WeakFactorization.Fans.LatticeMultiplicity
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical
open Module

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem multiplicity_one_step : MultiplicityOneIsRegular := by
  intro m σ h hmult
  
  let v : ↥(↑σ : Set (Fin (m + 1) → ℤ)) → (Fin m → ℤ) := fun u => primitivePart (projInt (u : Fin (m + 1) → ℤ))
  have hrange : (projImage σ : Set (Fin m → ℤ)) = Set.range v := by
    ext x; simp [projImage, v]
  
  let castZ : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℚ) := ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap
  have hliQ := h.linearIndependent_primitivePart
  have hliZ : LinearIndependent ℤ v := by
    exact LinearIndependent.of_comp castZ (hliQ.restrict_scalars' ℤ)
  
  have hsat_le : saturation (projImage σ) ≤ AddSubgroup.closure (projImage σ : Set (Fin m → ℤ)) := by
    unfold projectionMultiplicity at hmult
    rw [if_pos h] at hmult
    have hne := relIndex_ne_zero_of_projectionIndependent h
    have h1 : (AddSubgroup.closure (projImage σ : Set (Fin m → ℤ))).relIndex (saturation (projImage σ)) = 1 := by
      omega
    exact AddSubgroup.relIndex_eq_one.mp h1
  let S : Submodule ℤ (Fin m → ℤ) := Submodule.span ℤ (Set.range v)
  have hS_memiff : ∀ x, x ∈ S ↔ x ∈ AddSubgroup.closure (projImage σ : Set (Fin m → ℤ)) := by
    intro x
    rw [hrange, ← Submodule.span_int_eq_addSubgroupClosure]
    rfl
  
  have hS_sat : ∀ (k : ℤ) (x : Fin m → ℤ), k ≠ 0 → k • x ∈ S → x ∈ S := by
    intro k x hk hx
    rw [hS_memiff] at hx ⊢
    apply hsat_le
    have hx' := closure_le_saturation σ hx
    change castZ (k • x) ∈ Submodule.span ℚ (toRatVec '' (projImage σ : Set (Fin m → ℤ))) at hx'
    change castZ x ∈ Submodule.span ℚ (toRatVec '' (projImage σ : Set (Fin m → ℤ)))
    rw [map_zsmul] at hx'
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have : castZ x = (k : ℚ)⁻¹ • ((k : ℚ) • castZ x) := by
      rw [smul_smul, inv_mul_cancel₀ hkq, one_smul]
    rw [this]
    apply Submodule.smul_mem
    rw [← Int.cast_smul_eq_zsmul ℚ k (castZ x)] at hx'
    exact hx'
  
  have htf : Module.IsTorsionFree ℤ ((Fin m → ℤ) ⧸ S) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r q hq
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.Quotient.mk_eq_zero]
      exact hS_sat r y hr hq
  obtain ⟨t, ht⟩ := S.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ S)
  have ht' : ∀ q, S.mkQ (t q) = q := fun q => LinearMap.congr_fun ht q
  have htinj : Function.Injective t := fun a b hab => by
    rw [← ht' a, ← ht' b, hab]
  have hcompl : IsCompl S (LinearMap.range t) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hxS ⟨q, rfl⟩
      have : S.mkQ (t q) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hxS
      rw [ht'] at this
      rw [this, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x - t (S.mkQ x)) + t (S.mkQ x) := by abel
      rw [hx]
      apply Submodule.add_mem_sup
      · have h0 : S.mkQ (x - t (S.mkQ x)) = 0 := by rw [map_sub, ht', sub_self]
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      · exact LinearMap.mem_range_self t _
  let bS : Basis ↥(↑σ : Set (Fin (m + 1) → ℤ)) ℤ S := Basis.span hliZ
  let bQ := Module.Free.chooseBasis ℤ ((Fin m → ℤ) ⧸ S)
  let bR : Basis _ ℤ (LinearMap.range t) := bQ.map (LinearEquiv.ofInjective t htinj)
  let B0 : Basis _ ℤ (Fin m → ℤ) := (bS.prod bR).map (Submodule.prodEquivOfIsCompl S (LinearMap.range t) hcompl)
  have hB0 : ∀ u : ↥(↑σ : Set (Fin (m + 1) → ℤ)), B0 (Sum.inl u) = v u := by
    intro u
    simp [B0, bS, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
    rw [Basis.span_apply]
  let e := B0.indexEquiv (Pi.basisFun ℤ (Fin m))
  refine ⟨B0.reindex e, ?_⟩
  rw [Basis.range_reindex, hrange]
  rintro _ ⟨u, rfl⟩
  exact ⟨Sum.inl u, hB0 u⟩

end Desingularization.WeakFactorization.Fans
