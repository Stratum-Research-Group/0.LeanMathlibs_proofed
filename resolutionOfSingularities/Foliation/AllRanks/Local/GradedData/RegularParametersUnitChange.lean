import Foliation.AllRanks.Local.GradedData.RegularParametersKummerTower
import Foliation.AllRanks.Local.GradedData.KummerNormalisationBasics
import Foliation.Curves.LocalToGlobal.KummerDataTransportAllMaximal
import Foliation.Curves.LocalToGlobal.KummerDataUnitMultiples
import Foliation.Curves.LocalToGlobal.KummerCompositum

namespace Foliation.AllRanks.Local.GradedData
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep GradedData Curves.LocalToGlobal

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

theorem partOfRegularParametersAt_mul_units {k L : Type u} [Field k] [Field L] [Algebra k L] {r : ℕ} (n : Fin r → L)
    (Ot : Subalgebra k L) (M : Ideal Ot) (w : Fin r → L)
    (hwS : ∀ i, w i ≠ 0 ∧ w i ∈ Desingularization.LogRegularModels.localizationAt Ot M ∧ (w i)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M)
    (h : PartOfRegularParametersAt n Ot M) : PartOfRegularParametersAt (fun i => w i * n i) Ot M := by
  obtain ⟨hM, hreg, hv2a, hv2b⟩ := h
  set S := Desingularization.LogRegularModels.localizationAt Ot M with hSdef
  have hw0 : ∀ i, w i ≠ 0 := fun i => (hwS i).1
  refine ⟨hM, hreg, fun i => ?_, fun c hc hsum i => ?_⟩
  · refine ⟨S.mul_mem (hwS i).2.1 (hv2a i).1, ?_⟩
    rw [isNonunitIn_unit_mul_iff (hw0 i) (hwS i).2.1 (hwS i).2.2]
    exact (hv2a i).2
  · have hc' : ∀ j, c j * w j ∈ S := fun j => S.mul_mem (hc j) (hwS j).2.1
    have hsum' : (∑ j, (c j * w j) * n j) ∈ maximalIdealSqSet S := by
      have e : (∑ j, (c j * w j) * n j) = ∑ j, c j * (w j * n j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [e]; exact hsum
    have h1 := hv2b _ hc' hsum' i
    rw [mul_comm, isNonunitIn_unit_mul_iff (hw0 i) (hwS i).2.1 (hwS i).2.2] at h1
    exact h1

theorem partOfRegularParametersAt_transport {k L₁ L₂ : Type u} [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (τ : L₁ ≃ₐ[k] L₂) {r : ℕ} (n : Fin r → L₁) {Ot₁ : Subalgebra k L₁} {M₁ : Ideal Ot₁}
    {Ot₂ : Subalgebra k L₂} {M₂ : Ideal Ot₂} (hM₂ : M₂.IsMaximal)
    (hS : ∀ z, z ∈ Desingularization.LogRegularModels.localizationAt Ot₂ M₂ ↔ τ.symm z ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁)
    (h : PartOfRegularParametersAt n Ot₁ M₁) : PartOfRegularParametersAt (fun i => τ (n i)) Ot₂ M₂ := by
  obtain ⟨-, hreg, hv2a, hv2b⟩ := h
  refine ⟨hM₂, isRegularLocalRing_of_algEquiv τ hS hreg, fun i => ?_, fun c hc hsum i => ?_⟩
  · refine ⟨(algEquiv_apply_mem_iff τ hS (n i)).2 (hv2a i).1, ?_⟩
    rw [isNonunitIn_algEquiv_apply_iff τ hS]; exact (hv2a i).2
  · have hc' : ∀ j, τ.symm (c j) ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁ := fun j => (hS (c j)).1 (hc j)
    have hsum' : (∑ j, τ.symm (c j) * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot₁ M₁) := by
      rw [← algEquiv_apply_mem_maximalIdealSqSet_iff τ hS, map_sum]
      have e1 : (∑ j, τ (τ.symm (c j) * n j)) = ∑ j, c j * τ (n j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, τ.apply_symm_apply]
      rw [e1]; exact hsum
    have h1 := hv2b _ hc' hsum' i
    rw [← isNonunitIn_algEquiv_apply_iff τ hS, τ.apply_symm_apply] at h1
    exact h1

theorem partOfRegularParametersAt_transport_all_maximal {k K L₁ L₂ : Type u} [Field k] [Field K] [Algebra k K] [Field L₁] [Field L₂] [Algebra K L₁]
    [Algebra K L₂] [Algebra k L₁] [Algebra k L₂] [IsScalarTower k K L₁] [IsScalarTower k K L₂]
    (y : Subalgebra k K) (e : L₁ ≃ₐ[K] L₂) {r : ℕ}
    (n : Fin r → L₁) (Ot₁ : Subalgebra k L₁) (Ot₂ : Subalgebra k L₂)
    (hO₁ : (Ot₁ : Set L₁) = integralClosureSet (L := L₁) y) (hO₂ : (Ot₂ : Set L₂) = integralClosureSet (L := L₂) y)
    (h : ∀ M₁ : Ideal Ot₁, M₁.IsMaximal → PartOfRegularParametersAt n Ot₁ M₁) :
    ∀ M₂ : Ideal Ot₂, M₂.IsMaximal → PartOfRegularParametersAt (fun i => e (n i)) Ot₂ M₂ := by
  intro M₂ hM₂
  set τ : L₁ ≃ₐ[k] L₂ := e.restrictScalars k with hτ
  have hmem₁ : ∀ x, x ∈ Ot₁ ↔ x ∈ integralClosureSet (L := L₁) y := fun x => by rw [← SetLike.mem_coe, hO₁]
  have hmem₂ : ∀ x, x ∈ Ot₂ ↔ x ∈ integralClosureSet (L := L₂) y := fun x => by rw [← SetLike.mem_coe, hO₂]
  have hO : ∀ x, x ∈ Ot₂ ↔ τ.symm x ∈ Ot₁ := by
    intro x
    rw [hmem₁, hmem₂]
    constructor
    · intro hx; exact map_mem_ocl y (e.symm : L₂ →ₐ[K] L₁) hx
    · intro hx
      have := map_mem_ocl y (e : L₁ →ₐ[K] L₂) hx
      have h2 : (e : L₁ →ₐ[K] L₂) (τ.symm x) = x := e.apply_symm_apply x
      rwa [h2] at this
  have hO' : ∀ x ∈ Ot₁, τ x ∈ Ot₂ := fun x hx => (hO (τ x)).2 (by rwa [τ.symm_apply_apply])
  let ψ : Ot₁ →+* Ot₂ :=
    { toFun := fun x => ⟨τ x, hO' x x.2⟩
      map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ _ _),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ _ _) }
  have hψ : Function.Surjective ψ := fun z =>
    ⟨⟨τ.symm z, (hO z).1 z.2⟩, Subtype.ext (τ.apply_symm_apply _)⟩
  have hM₁ : (M₂.comap ψ).IsMaximal := Ideal.comap_isMaximal_of_surjective ψ hψ
  exact partOfRegularParametersAt_transport τ n hM₂ (mem_localizationAt_iff_algEquiv_symm τ hO (fun x hx hx' => Iff.rfl)) (h _ hM₁)

section one
variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem partOfRegularParametersAt_all_of_one {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) {M : Ideal (normalizationInExtension (L := L) y)} (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M) :
    ∀ M' : Ideal (normalizationInExtension (L := L) y), M'.IsMaximal → PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M' := by
  intro M' hM'
  obtain ⟨σ, hσ⟩ := galois_transitive_on_localizationAt hS M M' hW.1 hM'
  have h1 := partOfRegularParametersAt_transport (σ.restrictScalars k) n hM' hσ hW
  have hm : 0 < m := hS.2.2.2.2.1
  have hn := hS.2.2.2.2.2.2.1
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have hz : ∀ i, (σ (n i) / n i) ^ m = 1 := fun i => by
    rw [div_pow, ← map_pow, hn i, AlgEquiv.commutes, div_self]
    rw [← hn i]; exact pow_ne_zero _ (hn0 i)
  have hzin : ∀ i, (σ (n i) / n i)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M' := fun i =>
    Curves.LocalToGlobal.le_localizationAt _ M' (rootOfUnity_mem_otv y hm (by rw [inv_pow, hz i, inv_one]))
  have hzin' : ∀ i, (σ (n i) / n i) ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M' := fun i =>
    Curves.LocalToGlobal.le_localizationAt _ M' (rootOfUnity_mem_otv y hm (hz i))
  have hσn0 : ∀ i, σ (n i) ≠ 0 := fun i => (map_ne_zero σ).2 (hn0 i)
  have h2 := partOfRegularParametersAt_mul_units (fun i => (σ.restrictScalars k) (n i)) (normalizationInExtension (L := L) y) M' (fun i => (σ (n i) / n i)⁻¹)
    (fun i => ⟨inv_ne_zero (div_ne_zero (hσn0 i) (hn0 i)), hzin i, by rw [inv_inv]; exact hzin' i⟩) h1
  convert h2 using 1
  funext i
  show n i = (σ (n i) / n i)⁻¹ * σ (n i)
  rw [inv_div, div_mul_cancel₀ _ (hσn0 i)]

end one

theorem partOfRegularParametersAt_ascend_along_embedding {k K L T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Field T] [Algebra K T] [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T]
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (σ : L →ₐ[K] T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : σ.fieldRange ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    {r : ℕ} (n : Fin r → L)
    (Ot : Subalgebra k L) (hOt : (Ot : Set L) = integralClosureSet (L := L) y)
    (hVG : ∀ M : Ideal Ot, M.IsMaximal → PartOfRegularParametersAt n Ot M) :
    ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal → PartOfRegularParametersAt (fun i => σ (n i)) (integralClosureSubalgebra y T) M := by
  have h1 := partOfRegularParametersAt_transport_all_maximal y (AlgEquiv.ofInjectiveField σ) n Ot
    (integralClosureSubalgebra y σ.fieldRange) hOt (coe_integralClosureSubalgebra y σ.fieldRange) hVG
  exact partOfRegularParametersAt_ascend_kummerTower y σ.fieldRange U w hm hU hw hsup _ h1

theorem partOfRegularParametersAt_descend_along_embedding {k K L T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Field T] [Algebra K T] [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T]
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (σ : L →ₐ[K] T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : σ.fieldRange ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    {r : ℕ} (n : Fin r → L)
    (hVG : ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal → PartOfRegularParametersAt (fun i => σ (n i)) (integralClosureSubalgebra y T) M)
    (Ot : Subalgebra k L) (hOt : (Ot : Set L) = integralClosureSet (L := L) y) :
    ∀ M : Ideal Ot, M.IsMaximal → PartOfRegularParametersAt n Ot M := by
  have h1 := partOfRegularParametersAt_descend_kummerTower y σ.fieldRange U w hm hU hw hsup
    (fun i => AlgEquiv.ofInjectiveField σ (n i)) hVG
  have h2 := partOfRegularParametersAt_transport_all_maximal y (AlgEquiv.ofInjectiveField σ).symm _
    (integralClosureSubalgebra y σ.fieldRange) Ot (coe_integralClosureSubalgebra y σ.fieldRange) hOt h1
  intro M hM
  convert h2 M hM using 2
  exact ((AlgEquiv.ofInjectiveField σ).symm_apply_apply _).symm

theorem partOfRegularParametersAt_of_unit_ratio {k K T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field T] [Algebra K T] [Algebra k T] [IsScalarTower k K T] (y : Subalgebra k K)
    {r m : ℕ} (hm : 0 < m) (n n' : Fin r → T)
    (υ : Fin r → K) (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y)
    (hn0 : ∀ i, n i ≠ 0) (hn'0 : ∀ i, n' i ≠ 0) (hw : ∀ i, (n' i / n i) ^ m = algebraMap K T (υ i))
    (hVG : ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal → PartOfRegularParametersAt n (integralClosureSubalgebra y T) M) :
    ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal → PartOfRegularParametersAt n' (integralClosureSubalgebra y T) M := by
  intro M hM
  have h := partOfRegularParametersAt_mul_units n (integralClosureSubalgebra y T) M (fun i => n' i / n i)
    (fun i => ⟨div_ne_zero (hn'0 i) (hn0 i),
      mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (IsIntegral.of_pow hm (by
        rw [hw i]; exact isIntegral_algebraMap (x := (⟨υ i, (hυ i).1⟩ : y))))),
      mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (IsIntegral.of_pow hm (by
        rw [inv_pow, hw i, ← map_inv₀]; exact isIntegral_algebraMap (x := (⟨(υ i)⁻¹, (hυ i).2.2⟩ : y)))))⟩)
    (hVG M hM)
  have e : (fun i => n' i / n i * n i) = n' := funext fun i => div_mul_cancel₀ _ (hn0 i)
  rwa [e] at h

theorem partOfRegularParametersAt_unit_multiple_in_common_field {k K L L' T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L']
    [Field T] [Algebra K T] [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T]
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (σ1 : L →ₐ[K] T) (σ2 : L' →ₐ[K] T)
    (htop : ∀ X : IntermediateField K T, (∀ x, σ1 x ∈ X) → (∀ x, σ2 x ∈ X) → X = ⊤)
    {r m : ℕ} (G : Fin r → K) (hm : 0 < m)
    (n : Fin r → L) (ζ : L) (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (Ot : Subalgebra k L) (hOt : (Ot : Set L) = integralClosureSet (L := L) y)
    (hVG : ∀ M : Ideal Ot, M.IsMaximal → PartOfRegularParametersAt n Ot M)
    (υ : Fin r → K) (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y)
    (n' : Fin r → L') (ζ' : L') (hn' : ∀ i, n' i ^ m = algebraMap K L' (υ i * G i)) (hζ' : IsPrimitiveRoot ζ' m)
    (hadj' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤)
    (Ot' : Subalgebra k L') (hOt' : (Ot' : Set L') = integralClosureSet (L := L') y) :
    ∀ M' : Ideal Ot', M'.IsMaximal → PartOfRegularParametersAt n' Ot' M' := by
  obtain ⟨M0, hM0⟩ := Ideal.exists_maximal Ot
  have hn0 : ∀ i, n i ≠ 0 := root_ne_zero_of_partOfRegularParametersAt (hVG M0 hM0)
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)
  have hn'0 : ∀ i, n' i ≠ 0 := fun i h0 => by
    have := hn' i
    rw [h0, zero_pow hm.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L').injective] at this
    exact mul_ne_zero (hυ i).2.1 (hG0 i) this
  have hσ1n : ∀ i, σ1 (n i) ≠ 0 := fun i => (map_ne_zero_iff σ1 σ1.injective).2 (hn0 i)
  have hσ2n : ∀ i, σ2 (n' i) ≠ 0 := fun i => (map_ne_zero_iff σ2 σ2.injective).2 (hn'0 i)
  have hGT : ∀ i, algebraMap K T (G i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (algebraMap K T).injective).2 (hG0 i)
  have hw : ∀ i, (σ2 (n' i) / σ1 (n i)) ^ m = algebraMap K T (υ i) := by
    intro i
    rw [div_pow, ← map_pow, ← map_pow, hn', hn, AlgHom.commutes, AlgHom.commutes, map_mul]
    exact mul_div_cancel_right₀ _ (hGT i)
  have hw' : ∀ i, (σ1 (n i) / σ2 (n' i)) ^ m = algebraMap K T (υ i)⁻¹ := by
    intro i
    rw [div_pow, ← map_pow, ← map_pow, hn', hn, AlgHom.commutes, AlgHom.commutes, map_mul, map_inv₀,
      mul_comm, ← div_div, div_self (hGT i), one_div]
  have hsup1 := fieldRange_sup_adjoin_kummerRatios_eq_top σ1 σ2 htop hm n n' ζ ζ' hζ hζ' hadj' hσ1n
  have hsup2 := fieldRange_sup_adjoin_kummerRatios_eq_top σ2 σ1 (fun X h2 h1 => htop X h1 h2) hm n' n ζ' ζ hζ' hζ hadj hσ2n
  have hV2 := partOfRegularParametersAt_ascend_along_embedding y σ1 υ _ hm hυ hw hsup1 n Ot hOt hVG
  have hV3 := partOfRegularParametersAt_of_unit_ratio y hm _ _ υ hυ hσ1n hσ2n hw hV2
  exact partOfRegularParametersAt_descend_along_embedding y σ2 (fun j => (υ j)⁻¹) _ hm
    (fun j => ⟨(hυ j).2.2, inv_ne_zero (hυ j).2.1, by rw [inv_inv]; exact (hυ j).1⟩) hw' hsup2
    n' hV3 Ot' hOt'

theorem partOfRegularParametersAt_unit_multiple {k K L L' : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L']
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    {r m : ℕ} (G : Fin r → K) (hm : 0 < m)
    (n : Fin r → L) (ζ : L) (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (Ot : Subalgebra k L) (hOt : (Ot : Set L) = integralClosureSet (L := L) y)
    (hVG : ∀ M : Ideal Ot, M.IsMaximal → PartOfRegularParametersAt n Ot M)
    (υ : Fin r → K) (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y)
    (n' : Fin r → L') (ζ' : L') (hn' : ∀ i, n' i ^ m = algebraMap K L' (υ i * G i)) (hζ' : IsPrimitiveRoot ζ' m)
    (hadj' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤)
    (Ot' : Subalgebra k L') (hOt' : (Ot' : Set L') = integralClosureSet (L := L') y) :
    ∀ M' : Ideal Ot', M'.IsMaximal → PartOfRegularParametersAt n' Ot' M' := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hGal, hFin⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm G n ζ hn hζ hadj
  obtain ⟨hGal', hFin'⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm (fun i => υ i * G i) n' ζ' hn' hζ' hadj'
  haveI := hGal; haveI := hFin; haveI := hGal'; haveI := hFin'
  let f1 : L →ₐ[K] AlgebraicClosure L' := IsAlgClosed.lift
  let f2 : L' →ₐ[K] AlgebraicClosure L' := IsScalarTower.toAlgHom K L' (AlgebraicClosure L')
  haveI : IsGalois K f1.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField f1)
  haveI : IsGalois K f2.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField f2)
  haveI : FiniteDimensional K f1.fieldRange := (AlgEquiv.ofInjectiveField f1).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K f2.fieldRange := (AlgEquiv.ofInjectiveField f2).toLinearEquiv.finiteDimensional
  exact partOfRegularParametersAt_unit_multiple_in_common_field (T := ↥(f1.fieldRange ⊔ f2.fieldRange)) y (toFieldRangeSupLeft f1 f2)
    (toFieldRangeSupRight f1 f2) (eq_top_of_contains_fieldRanges f1 f2) G hm n ζ hn hζ hadj Ot hOt hVG υ hυ
    n' ζ' hn' hζ' hadj' Ot' hOt'

end Foliation.AllRanks.Local.GradedData
