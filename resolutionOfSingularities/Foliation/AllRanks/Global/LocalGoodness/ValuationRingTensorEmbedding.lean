import Foliation.AllRanks.Global.LocalGoodness.PrimeOfTensorOverPrimes
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open InvariantIdeals TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable abbrev subalgebraInclusionAlgebra {C' S : Subalgebra k E} (h : C' ≤ S) : Algebra C' S :=
  (Subalgebra.inclusion h).toRingHom.toAlgebra

noncomputable def subalgebraValAlgHom {C' S : Subalgebra k E} (h : C' ≤ S) : letI := subalgebraInclusionAlgebra h; S →ₐ[C'] E :=
  letI := subalgebraInclusionAlgebra h
  { toRingHom := S.val.toRingHom, commutes' := fun _ => rfl }

noncomputable def subalgebraTensorMulMap {C' O Cc : Subalgebra k E} (hO : C' ≤ O) (h : C' ≤ Cc) :
    letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h; O ⊗[C'] Cc →ₐ[C'] E :=
  letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h
  Algebra.TensorProduct.lift (subalgebraValAlgHom hO) (subalgebraValAlgHom h) (fun _ _ => Commute.all _ _)

theorem subalgebraTensorMulMap_tmul {C' O Cc : Subalgebra k E} (hO : C' ≤ O) (h : C' ≤ Cc) (o : O) (c : Cc) :
    letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h; subalgebraTensorMulMap hO h (o ⊗ₜ[C'] c) = (o : E) * (c : E) := by
  simp [subalgebraTensorMulMap, subalgebraValAlgHom]

theorem le_fractionFieldIn_toSubalgebra (C' : Subalgebra k E) : C' ≤ (fractionFieldIn C').toSubalgebra :=
  fun x hx => IntermediateField.subset_adjoin k _ hx

theorem inv_mem_fractionFieldIn_toSubalgebra (C' : Subalgebra k E) (s : C') : (s : E)⁻¹ ∈ (fractionFieldIn C').toSubalgebra :=
  (fractionFieldIn C').inv_mem (IntermediateField.subset_adjoin k _ s.2)

theorem fractionFieldIn_tensor_exists_inv_tmul {C' Cc : Subalgebra k E} (h : C' ≤ Cc) :
    letI := subalgebraInclusionAlgebra (le_fractionFieldIn_toSubalgebra C'); letI := subalgebraInclusionAlgebra h;
    ∀ t : (fractionFieldIn C').toSubalgebra ⊗[C'] Cc, ∃ s : C', (s : E) ≠ 0 ∧ ∃ c : Cc,
      t = (⟨(s : E)⁻¹, inv_mem_fractionFieldIn_toSubalgebra C' s⟩ : (fractionFieldIn C').toSubalgebra) ⊗ₜ[C'] c := by
  letI := subalgebraInclusionAlgebra (le_fractionFieldIn_toSubalgebra C'); letI := subalgebraInclusionAlgebra h
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, by simp, 0, by rw [TensorProduct.tmul_zero]⟩
  | tmul x c =>
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := exists_div_ne_zero_of_mem_fractionFieldIn (x : E) x.2
    refine ⟨⟨b, hb⟩, hb0, (⟨a, ha⟩ : C') • c, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    apply Subtype.ext
    show (x : E) = (a : E) * (b : E)⁻¹
    rw [hx, div_eq_mul_inv]
  | add x y hx hy =>
    obtain ⟨s, hs, c, rfl⟩ := hx
    obtain ⟨t, ht, d, rfl⟩ := hy
    refine ⟨s * t, by simp [hs, ht], t • c + s • d, ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    congr 1 <;> congr 1 <;> apply Subtype.ext
    · show ((s : E))⁻¹ = (t : E) * ((s : E) * (t : E))⁻¹
      field_simp
    · show ((t : E))⁻¹ = (s : E) * ((s : E) * (t : E))⁻¹
      field_simp

theorem subalgebraTensorMulMap_fractionFieldIn_injective {C' Cc : Subalgebra k E} (h : C' ≤ Cc) :
    letI := subalgebraInclusionAlgebra (le_fractionFieldIn_toSubalgebra C'); letI := subalgebraInclusionAlgebra h; Function.Injective (subalgebraTensorMulMap (le_fractionFieldIn_toSubalgebra C') h) := by
  letI := subalgebraInclusionAlgebra (le_fractionFieldIn_toSubalgebra C'); letI := subalgebraInclusionAlgebra h
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, hs, c, rfl⟩ := fractionFieldIn_tensor_exists_inv_tmul h t
  rw [subalgebraTensorMulMap_tmul] at ht
  have hc : (c : E) = 0 := by
    rcases mul_eq_zero.1 ht with h1 | h1
    · exact absurd h1 (inv_ne_zero hs)
    · exact h1
  rw [show c = 0 from Subtype.ext hc, TensorProduct.tmul_zero]

theorem subalgebraTensorMulMap_injective {C' O Cc : Subalgebra k E} (hO : C' ≤ O) (h : C' ≤ Cc)
    (hOL : ∀ x ∈ O, x ∈ fractionFieldIn C') (hflat : letI := subalgebraInclusionAlgebra h; Module.Flat C' Cc) :
    letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h; Function.Injective (subalgebraTensorMulMap hO h) := by
  letI := subalgebraInclusionAlgebra hO; letI := subalgebraInclusionAlgebra h; letI := subalgebraInclusionAlgebra (le_fractionFieldIn_toSubalgebra C')
  haveI := hflat
  have hOLe : O ≤ (fractionFieldIn C').toSubalgebra := fun x hx => hOL x hx
  let ι : O →ₗ[C'] (fractionFieldIn C').toSubalgebra :=
    { toFun := Subalgebra.inclusion hOLe
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := Subalgebra.inclusion_injective hOLe
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := Cc) ι hι
  have h2 := subalgebraTensorMulMap_fractionFieldIn_injective h
  have hfac : ∀ t, subalgebraTensorMulMap hO h t = subalgebraTensorMulMap (le_fractionFieldIn_toSubalgebra C') h (ι.rTensor Cc t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul o c => rw [LinearMap.rTensor_tmul, subalgebraTensorMulMap_tmul, subalgebraTensorMulMap_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro x y hxy
  apply h1
  apply h2
  rw [← hfac, ← hfac, hxy]

end Foliation.AllRanks.Global.LocalGoodness
