import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterionProof
import Mathlib.RingTheory.Ideal.Over
open TensorProduct LinearMap

universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

theorem eq_zero_of_mem_pow_smul_top_of_le_jacobson (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M] (I : Ideal A)
    (hIB : I.map (algebraMap A B) ≤ Ideal.jacobson ⊥) (J : Ideal A) (x : J ⊗[A] M)
    (h : ∀ n : ℕ, x ∈ (I ^ n • ⊤ : Submodule A (J ⊗[A] M))) : x = 0 := by
  have := moduleFinite_tensor_ideal A B M J
  set y := TensorProduct.comm A J M x with hyd
  have hy : ∀ n : ℕ, y ∈ ((I.map (algebraMap A B)) ^ n • ⊤ : Submodule B (M ⊗[A] J)) := by
    intro n
    have h1 : y ∈ (I ^ n • ⊤ : Submodule A (M ⊗[A] J)) := by
      have := Submodule.mem_map_of_mem (f := (TensorProduct.comm A J M).toLinearMap) (h n)
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    refine Submodule.smul_induction_on
      (p := fun z => z ∈ ((I.map (algebraMap A B)) ^ n • ⊤ : Submodule B (M ⊗[A] J))) h1
      (fun a ha z _ => ?_) (fun z w hz hw => Submodule.add_mem _ hz hw)
    rw [← algebraMap_smul B a z]
    exact Submodule.smul_mem_smul (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha)
      Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := M ⊗[A] J) _
    (by simpa only [Ideal.jacobson_bot] using hIB)
  have hy0 : y = 0 := by
    have : y ∈ (⨅ i : ℕ, (I.map (algebraMap A B)) ^ i • ⊤ : Submodule B (M ⊗[A] J)) :=
      Submodule.mem_iInf _ |>.mpr hy
    rw [hbot] at this
    exact (Submodule.mem_bot B).mp this
  exact (TensorProduct.comm A J M).map_eq_zero_iff.mp hy0

theorem flat_of_le_jacobson_of_flat_quotient (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [AddCommGroup M] [Module A M]
    [Module B M] [IsScalarTower A B M] [Module.Finite B M] (I : Ideal A)
    (hIB : I.map (algebraMap A B) ≤ Ideal.jacobson ⊥)
    (hF : Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)))
    (hT : Function.Injective (TensorProduct.lift ((LinearMap.lsmul A M).comp I.subtype))) :
    Module.Flat A M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact eq_zero_of_mem_pow_smul_top_of_le_jacobson A B M I hIB J x (mem_pow_smul_top_of_rTensor_eq_zero (rTensor_subtype_injective_of_lift_injective hT) J x hx)

theorem flat_quotient_smul_top_of_flat_quotient_map (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (h : Module.Flat (R ⧸ I) (S ⧸ I.map (algebraMap R S))) :
    Module.Flat (R ⧸ I) (S ⧸ I • (⊤ : Submodule R S)) := by
  let e0 : (S ⧸ I • (⊤ : Submodule R S)) ≃ₗ[R] S ⧸ I.map (algebraMap R S) :=
    (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
      (Submodule.Quotient.restrictScalarsEquiv R (I.map (algebraMap R S)))
  let e : (S ⧸ I • (⊤ : Submodule R S)) ≃ₗ[R ⧸ I] S ⧸ I.map (algebraMap R S) :=
    { e0 with
      map_smul' := fun rb y => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rb
        induction y using Submodule.Quotient.induction_on with
        | H s =>
          rw [Module.Quotient.mk_smul_mk]
          change e0 (Submodule.Quotient.mk (r • s)) =
            Ideal.Quotient.mk I r • e0 (Submodule.Quotient.mk s)
          simp only [e0, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
            Submodule.Quotient.restrictScalarsEquiv_mk]
          rw [Algebra.smul_def]
          exact (Ideal.Quotient.mk_smul_mk_quotient_map_quotient (p := I) (S := S) r s).symm }
  exact Module.Flat.of_linearEquiv e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion
