import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.TorOneVanishing
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open TensorProduct LinearMap

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

variable {A : Type u} [CommRing A] {M : Type w} [AddCommGroup M] [Module A M]

theorem rTensor_subtype_injective_of_lift_injective {I : Ideal A}
    (hT : Function.Injective (TensorProduct.lift ((LinearMap.lsmul A M).comp I.subtype))) :
    Function.Injective (I.subtype.rTensor M) := by
  rw [← LinearMap.lid_comp_rTensor, LinearMap.coe_comp] at hT
  exact hT.of_comp

theorem lTensor_mkQ_smul_top_injective (I : Ideal A) {X : Type*} [AddCommGroup X] [Module A X]
    (hX : ∀ a ∈ I, ∀ x : X, a • x = 0) :
    Function.Injective ((I • (⊤ : Submodule A M)).mkQ.lTensor X) := by
  set P := I • (⊤ : Submodule A M)
  have hex := lTensor_exact X (LinearMap.exact_subtype_mkQ P) (Submodule.mkQ_surjective P)
  have h0 : P.subtype.lTensor X = 0 := by
    apply TensorProduct.ext'
    rintro x ⟨n, hn⟩
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, LinearMap.zero_apply]
    refine Submodule.smul_induction_on (p := fun n => x ⊗ₜ[A] n = (0 : X ⊗[A] M)) hn
      (fun a ha m _ => ?_) (fun m1 m2 h1 h2 => ?_)
    · rw [← smul_tmul, hX a ha, zero_tmul]
    · rw [tmul_add, h1, h2, add_zero]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := (hex z).mp hz
  rw [h0, LinearMap.zero_apply]

section

variable (I : Ideal A) [hF : Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

theorem rTensor_subtype_quotient_smul_top_injective (Jb : Ideal (A ⧸ I)) :
    Function.Injective ((Jb.subtype.restrictScalars A).rTensor (M ⧸ I • (⊤ : Submodule A M))) := by
  have : IsScalarTower A (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) :=
    (Module.isTorsionBySet_quotient_ideal_smul M I).isScalarTower
  have : TensorProduct.CompatibleSMul A (A ⧸ I) Jb (M ⧸ I • (⊤ : Submodule A M)) :=
    .of_algebraMap_surjective _ _ Ideal.Quotient.mk_surjective
  have : TensorProduct.CompatibleSMul A (A ⧸ I) (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) :=
    .of_algebraMap_surjective _ _ Ideal.Quotient.mk_surjective
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap
    (M := M ⧸ I • (⊤ : Submodule A M)) Jb.subtype Subtype.val_injective
  let e := TensorProduct.equivOfCompatibleSMul A (A ⧸ I) A Jb (M ⧸ I • (⊤ : Submodule A M))
  let e' := TensorProduct.equivOfCompatibleSMul A (A ⧸ I) A (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))
  have key : ∀ z, (Jb.subtype.restrictScalars A).rTensor (M ⧸ I • (⊤ : Submodule A M)) z =
      e' (Jb.subtype.rTensor _ (e.symm z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => rfl
    | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add]
  intro z1 z2 h
  rw [key, key] at h
  exact e.symm.injective (h1 (e'.injective h))

end

section

variable {I : Ideal A} [hF : Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

theorem rTensor_subtype_injective_of_le (hT : Function.Injective (I.subtype.rTensor M)) (J : Ideal A)
    (hIleJ : I ≤ J) : Function.Injective (J.subtype.rTensor M) := by
  let Jb : Ideal (A ⧸ I) := J.map (Ideal.Quotient.mk I)
  let π : J →ₗ[A] Jb :=
    { toFun := fun j => ⟨Ideal.Quotient.mk I j, Ideal.mem_map_of_mem _ j.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun a b => by ext; simp [Algebra.smul_def] }
  let JbA : Jb →ₗ[A] A ⧸ I := Jb.subtype.restrictScalars A
  let mkA : A →ₗ[A] A ⧸ I := (Ideal.Quotient.mkₐ A I).toLinearMap
  have hsq : JbA ∘ₗ π = mkA ∘ₗ J.subtype := by ext; rfl
  have hπs : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hkill : ∀ a ∈ I, ∀ x : Jb, a • x = 0 := by
    intro a ha x
    ext
    simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have key : Function.Injective (JbA.rTensor M) := by
    have h1 := lTensor_mkQ_smul_top_injective (M := M) I hkill
    have h2 := rTensor_subtype_quotient_smul_top_injective (M := M) I Jb
    have hc : (JbA.rTensor (M ⧸ I • (⊤ : Submodule A M))) ∘ₗ
        ((I • (⊤ : Submodule A M)).mkQ.lTensor Jb) =
        ((I • (⊤ : Submodule A M)).mkQ.lTensor (A ⧸ I)) ∘ₗ (JbA.rTensor M) := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    have h3 : Function.Injective (((I • (⊤ : Submodule A M)).mkQ.lTensor (A ⧸ I)) ∘ₗ
        (JbA.rTensor M)) := by
      rw [← hc, LinearMap.coe_comp]; exact h2.comp h1
    rw [LinearMap.coe_comp] at h3
    exact h3.of_comp
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : JbA.rTensor M (π.rTensor M x) = JbA.rTensor M 0 := by
    rw [← LinearMap.rTensor_comp_apply, hsq, LinearMap.rTensor_comp_apply, hx, map_zero,
      map_zero]
  have h2 := key h1
  obtain ⟨y, rfl⟩ := ((rTensor_exact M (LinearMap.exact_subtype_ker_map π) hπs) x).mp h2
  have hinjc : Function.Injective (J.subtype ∘ₗ (LinearMap.ker π).subtype) :=
    J.injective_subtype.comp (LinearMap.ker π).injective_subtype
  have hrange : LinearMap.range ((LinearEquiv.refl A A).toLinearMap ∘ₗ
      (J.subtype ∘ₗ (LinearMap.ker π).subtype)) = I := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      have := LinearMap.mem_ker.mp j.2
      have h' : Ideal.Quotient.mk I ((j : J) : A) = 0 := congrArg Subtype.val this
      simpa using Ideal.Quotient.eq_zero_iff_mem.mp h'
    · intro ha
      refine ⟨⟨⟨a, hIleJ ha⟩, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
      ext
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hinj : Function.Injective ((J.subtype ∘ₗ (LinearMap.ker π).subtype).rTensor M) := by
    rw [LinearMap.rTensor_injective_iff_subtype hinjc (LinearEquiv.refl A A), hrange]
    exact hT
  have := hinj (by rw [LinearMap.rTensor_comp_apply, hx, map_zero] :
    (J.subtype ∘ₗ (LinearMap.ker π).subtype).rTensor M y =
      (J.subtype ∘ₗ (LinearMap.ker π).subtype).rTensor M 0)
  rw [this, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion
