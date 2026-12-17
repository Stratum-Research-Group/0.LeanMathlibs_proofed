import Foliation.AllRanks.Global.InvariantIdeals.StableEveryCoverStatements
import Foliation.AllRanks.Global.InvariantIdeals.ReesCriterionConsequences

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals
open scoped Pointwise

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_subalgebra_map_iff_symm (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (y : E) :
    y ∈ C.map σ.toAlgHom ↔ σ.symm y ∈ C := by
  constructor
  · intro hy
    obtain ⟨c, hc, rfl⟩ := Subalgebra.mem_map.1 hy
    show σ.symm (σ c) ∈ C
    rw [AlgEquiv.symm_apply_apply]; exact hc
  · intro hy
    exact Subalgebra.mem_map.2 ⟨_, hy, by simp⟩

theorem subalgebra_map_symm_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) :
    (C.map σ.toAlgHom).map σ.symm.toAlgHom = C := by
  ext y
  rw [mem_subalgebra_map_iff_symm, mem_subalgebra_map_iff_symm, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

theorem mem_intermediateField_map_iff_symm (σ : E ≃ₐ[k] E) (L : IntermediateField k E) (y : E) :
    y ∈ L.map σ.toAlgHom ↔ σ.symm y ∈ L := by
  constructor
  · intro hy
    obtain ⟨c, hc, rfl⟩ := (IntermediateField.mem_map _).1 hy
    show σ.symm (σ c) ∈ L
    rw [AlgEquiv.symm_apply_apply]; exact hc
  · intro hy
    exact (IntermediateField.mem_map _).2 ⟨_, hy, by simp⟩

theorem intermediateField_map_symm_map (σ : E ≃ₐ[k] E) (L : IntermediateField k E) :
    (L.map σ.toAlgHom).map σ.symm.toAlgHom = L := by
  ext y
  rw [mem_intermediateField_map_iff_symm, mem_intermediateField_map_iff_symm, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

theorem image_symm_image_algEquiv (σ : E ≃ₐ[k] E) (S : Set E) : σ.symm '' (σ '' S) = S := by
  rw [Set.image_image]; simp

theorem fractionFieldIn_map' (σ : E ≃ₐ[k] E) (C : Subalgebra k E) :
    fractionFieldIn (C.map σ.toAlgHom) = (fractionFieldIn C).map σ.toAlgHom := by
  unfold fractionFieldIn
  rw [IntermediateField.adjoin_map]
  rfl

theorem isIntegral_map_algEquiv (σ : E ≃ₐ[k] E) (C : Subalgebra k E) {x : E} (hx : IsIntegral C x) :
    IsIntegral (C.map σ.toAlgHom) (σ x) :=
  IsIntegral.map_of_comp_eq ((σ.subalgebraMap C).toRingEquiv.toRingHom) (σ.toAlgHom.toRingHom)
    (by ext c; rfl) hx

theorem normalizationIn_map_le (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (L : IntermediateField k E) :
    (normalizationIn C L).map σ.toAlgHom ≤ normalizationIn (C.map σ.toAlgHom) (L.map σ.toAlgHom) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
  refine Algebra.mem_inf.2 ⟨?_, (IntermediateField.mem_map _).2 ⟨x, mem_field_of_mem_normalizationIn hx, rfl⟩⟩
  show IsIntegral (C.map σ.toAlgHom) (σ x)
  exact isIntegral_map_algEquiv σ C (isIntegral_of_mem_normalizationIn hx)

theorem normalizationIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (L : IntermediateField k E) :
    (normalizationIn C L).map σ.toAlgHom = normalizationIn (C.map σ.toAlgHom) (L.map σ.toAlgHom) := by
  refine le_antisymm (normalizationIn_map_le σ C L) ?_
  intro y hy
  have h := normalizationIn_map_le σ.symm _ _ (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)
  rw [subalgebra_map_symm_map, intermediateField_map_symm_map] at h
  exact Subalgebra.mem_map.2 ⟨_, h, by simp⟩

theorem awayIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (f : E) :
    (awayIn C f).map σ.toAlgHom = awayIn (C.map σ.toAlgHom) (σ f) := by
  unfold awayIn
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, ← Subalgebra.coe_map, map_inv₀]
  rfl

theorem isEtaleOver_map (σ : E ≃ₐ[k] E) {C C' : Subalgebra k E} (h : IsEtaleOver C C') :
    IsEtaleOver (C.map σ.toAlgHom) (C'.map σ.toAlgHom) := by
  obtain ⟨hle, het⟩ := h
  refine ⟨Subalgebra.map_mono hle, ?_⟩
  let eC : C ≃ₐ[k] C.map σ.toAlgHom := σ.subalgebraMap C
  let eC' : C' ≃ₐ[k] C'.map σ.toAlgHom := σ.subalgebraMap C'
  letI iCC' : Algebra C C' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale C C' := het
  letI iAC : Algebra (C.map σ.toAlgHom) C := eC.symm.toRingEquiv.toRingHom.toAlgebra
  letI iAC' : Algebra (C.map σ.toAlgHom) C' :=
    ((Subalgebra.inclusion hle).toRingHom.comp eC.symm.toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower (C.map σ.toAlgHom) C C' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI iAB : Algebra (C.map σ.toAlgHom) (C'.map σ.toAlgHom) :=
    (Subalgebra.inclusion (Subalgebra.map_mono hle)).toRingHom.toAlgebra
  let e1 : (C.map σ.toAlgHom) ≃ₐ[C.map σ.toAlgHom] C :=
    AlgEquiv.ofRingEquiv (f := eC.symm.toRingEquiv) (fun _ => rfl)
  haveI : Algebra.Etale (C.map σ.toAlgHom) C := Algebra.Etale.of_equiv e1
  haveI : Algebra.Etale (C.map σ.toAlgHom) C' := Algebra.Etale.comp (C.map σ.toAlgHom) C C'
  let e2 : C' ≃ₐ[C.map σ.toAlgHom] (C'.map σ.toAlgHom) :=
    AlgEquiv.ofRingEquiv (f := eC'.toRingEquiv) (fun a => by
      apply Subtype.ext
      show σ ((eC.symm a : C) : E) = (a : E)
      show σ (σ.symm (a : E)) = (a : E)
      exact σ.apply_symm_apply _)
  exact Algebra.Etale.of_equiv e2

theorem finiteDimensional_map_algEquiv (σ : E ≃ₐ[k] E) (F0 L : IntermediateField k E) (h : F0 ≤ L)
    [FiniteDimensional F0 (IntermediateField.extendScalars h)] :
    FiniteDimensional (F0.map σ.toAlgHom)
      (IntermediateField.extendScalars (IntermediateField.map_mono σ.toAlgHom h)) := by
  let e₁ : F0 ≃+* (F0.map σ.toAlgHom) :=
    { toFun := fun x => ⟨σ x, (IntermediateField.mem_map _).2 ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨σ.symm y, (mem_intermediateField_map_iff_symm σ F0 y).1 y.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σ _ _)
      map_add' := fun x y => Subtype.ext (map_add σ _ _) }
  let e₂ : (IntermediateField.extendScalars h) ≃+*
      (IntermediateField.extendScalars (IntermediateField.map_mono σ.toAlgHom h)) :=
    { toFun := fun x => ⟨σ x, (IntermediateField.mem_map _).2 ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨σ.symm y, (mem_intermediateField_map_iff_symm σ L y).1 y.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σ _ _)
      map_add' := fun x y => Subtype.ext (map_add σ _ _) }
  exact Module.Finite.of_equiv_equiv e₁ e₂ (by ext x; rfl)

theorem isAdmissibleCover_map (σ : E ≃ₐ[k] E) {A A' : Subalgebra k E} {P : Set E} (h : IsAdmissibleCover A A' P) :
    IsAdmissibleCover (A.map σ.toAlgHom) (A'.map σ.toAlgHom) (σ '' P) := by
  obtain ⟨hA, L, hAL, hfin, hEq, hoff⟩ := h
  have hfr := fractionFieldIn_map' σ A
  have hAL' : fractionFieldIn (A.map σ.toAlgHom) ≤ L.map σ.toAlgHom := by
    rw [hfr]; exact IntermediateField.map_mono _ hAL
  refine ⟨IsIntegrallyClosed.of_equiv (σ.subalgebraMap A).toRingEquiv, L.map σ.toAlgHom, hAL', ?_, ?_, ?_⟩
  · have e : ∀ (F0 : IntermediateField k E) (_ : F0 = (fractionFieldIn A).map σ.toAlgHom)
        (h' : F0 ≤ L.map σ.toAlgHom), FiniteDimensional F0 (IntermediateField.extendScalars h') := by
      intro F0 hF h'; subst hF; exact finiteDimensional_map_algEquiv σ _ _ hAL
    exact e _ hfr hAL'
  · rw [hEq, normalizationIn_map]
  · rintro _ ⟨p, hp, rfl⟩ hp0
    have hp0' : p ≠ 0 := fun h0 => hp0 (by rw [h0, map_zero])
    have := isEtaleOver_map σ (hoff p hp hp0')
    rwa [awayIn_map, awayIn_map] at this

theorem map_mem_icl_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (I : Set E) {x : E} (hx : x ∈ Desingularization.LogRegularModels.integralClosureIdeal C I) :
    σ x ∈ Desingularization.LogRegularModels.integralClosureIdeal (C.map σ.toAlgHom) (σ '' I) := by
  obtain ⟨n, c, hn, hc, heq⟩ := hx
  refine ⟨n, fun i => σ (c i), hn, fun i => ?_, ?_⟩
  · have h1 := hc i
    rw [Submodule.span_pow] at h1
    rw [Submodule.span_pow]
    have h2 := map_mem_spanIn_map σ C (I ^ i) h1
    rw [Set.image_pow] at h2
    exact h2
  · have := congrArg σ heq
    simpa [map_add, map_sum, map_mul, map_pow] using this

theorem isIntegralClosureStable_map (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[k] E)
    (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P c : Set E) (h : IsIntegralClosureStable K F C P c) :
    IsIntegralClosureStable K F (C.map σ.toAlgHom) (σ '' P) (σ '' c) := by
  intro θ hθ x hx hxi
  have hσsK : ∀ a ∈ K, σ.symm a = a := fun a ha => by
    rw [AlgEquiv.symm_apply_eq]; exact (hσK a ha).symm
  have h1 := conjDerivation_mem_foliationLogDerivationExtensions K F σ.symm hσsK _ _ θ hθ
  rw [subalgebra_map_symm_map, image_symm_image_algEquiv] at h1
  have hx' : σ.symm x ∈ C := (mem_subalgebra_map_iff_symm σ C x).1 hx
  have hxi' : σ.symm x ∈ Desingularization.LogRegularModels.integralClosureIdeal C c := by
    have := map_mem_icl_map σ.symm _ _ hxi
    rwa [subalgebra_map_symm_map, image_symm_image_algEquiv] at this
  have h2 := h _ h1 _ hx' hxi'
  have h3 := map_mem_icl_map σ C c h2
  simp only [conjDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at h3
  exact h3

end Foliation.AllRanks.Global.InvariantIdeals
