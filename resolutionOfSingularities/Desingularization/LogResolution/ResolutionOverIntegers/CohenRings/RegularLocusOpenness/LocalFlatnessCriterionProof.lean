import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.TorOneVanishingTorsion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterionFormulation
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Tensor
open TensorProduct LinearMap IsLocalRing

universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

theorem moduleFinite_tensor_ideal (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [Algebra A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] (J : Ideal A) : Module.Finite B (M ⊗[A] J) := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := J)
  let ℓ : J → M →ₗ[B] M ⊗[A] J := fun j =>
    { toFun := fun m => m ⊗ₜ j
      map_add' := fun a b => add_tmul a b j
      map_smul' := fun b m => (smul_tmul' b m j).symm }
  let φ : (Fin k → M) →ₗ[B] M ⊗[A] J := ∑ i, (ℓ (s i)) ∘ₗ LinearMap.proj i
  refine Module.Finite.of_surjective φ ?_
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m j =>
    have hj : j ∈ Submodule.span A (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hj
    refine ⟨fun i => c i • m, ?_⟩
    rw [← hc, tmul_sum]
    simp [φ, ℓ, smul_tmul]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

theorem tensor_eq_zero_of_forall_mem_pow_smul_top (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M] (I : Ideal A)
    (hIB : I.map (algebraMap A B) ≤ maximalIdeal B) (J : Ideal A) (x : J ⊗[A] M)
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
  have hne : I.map (algebraMap A B) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hIB
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⊗[A] J) _ hne
  have hy0 : y = 0 := by
    have : y ∈ (⨅ i : ℕ, (I.map (algebraMap A B)) ^ i • ⊤ : Submodule B (M ⊗[A] J)) :=
      Submodule.mem_iInf _ |>.mpr hy
    rw [hbot] at this
    exact (Submodule.mem_bot B).mp this
  exact (TensorProduct.comm A J M).map_eq_zero_iff.mp hy0

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {M : Type w} [AddCommGroup M] [Module A M]
variable {I : Ideal A} [hF : Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M))]

theorem mem_pow_smul_top_of_rTensor_eq_zero (hT : Function.Injective (I.subtype.rTensor M)) (J : Ideal A)
    (x : J ⊗[A] M) (hx : J.subtype.rTensor M x = 0) (n : ℕ) :
    x ∈ (I ^ n • ⊤ : Submodule A (J ⊗[A] M)) := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I J
  have hAR : (I ^ (n + c) • ⊤ : Submodule A A) ⊓ J ≤ I ^ n • J := by
    rw [hc (n + c) (by omega), show n + c - c = n by omega]
    exact Submodule.smul_mono le_rfl inf_le_right
  let Q : Submodule A A := I ^ (n + c) • ⊤
  let φ : J →ₗ[A] A ⧸ Q := Q.mkQ ∘ₗ J.subtype
  let K := LinearMap.range φ
  let φ' : J →ₗ[A] K := φ.rangeRestrict
  let Jm : Submodule A J := Q.comap J.subtype
  have hex : Function.Exact Jm.subtype φ' := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict,
      LinearMap.ker_comp, Submodule.ker_mkQ]
  have hTor : TorOneVanishing A M ((A ⧸ Q) ⧸ K) := by
    refine torOneVanishing_of_pow_smul_eq_zero hT (n + c) _ (fun a ha z => ?_)
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      induction z using Submodule.Quotient.induction_on with
      | H b =>
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero Q).mpr (Submodule.smul_mem_smul ha Submodule.mem_top),
          Submodule.Quotient.mk_zero]
  have hK : Function.Injective (K.subtype.rTensor M) :=
    hTor _ _ K.subtype K.mkQ K.injective_subtype (Submodule.mkQ_surjective K)
      (LinearMap.exact_subtype_mkQ K)
  have hsq : K.subtype ∘ₗ φ' = Q.mkQ ∘ₗ J.subtype := by ext; rfl
  have h1 : φ'.rTensor M x = 0 := hK (by
    rw [← LinearMap.rTensor_comp_apply, hsq, LinearMap.rTensor_comp_apply, hx, map_zero, map_zero])
  obtain ⟨y, rfl⟩ := ((rTensor_exact M hex (LinearMap.surjective_rangeRestrict φ)) x).mp h1
  have hJm : ∀ j : J, j ∈ Jm → j ∈ (I ^ n • ⊤ : Submodule A J) := by
    intro j hj
    have h2 : (j : A) ∈ (I ^ n • J : Submodule A A) := hAR ⟨hj, j.2⟩
    have h3 : (I ^ n • J : Submodule A A) = (I ^ n • ⊤ : Submodule A J).map J.subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
    rw [h3] at h2
    obtain ⟨j', hj', hj'e⟩ := h2
    rwa [show j' = j from Subtype.ext hj'e] at hj'
  clear hx h1
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul j m0 =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    have := Submodule.mem_map_of_mem (f := (TensorProduct.mk A J M).flip m0) (hJm j j.2)
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.LocalFlatnessCriterion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

theorem localFlatnessCriterion : LocalFlatnessCriterion.{u,v,w} := by
  intro A B M _ _ _ _ _ _ _ _ _ _ _ I hIB hF hT
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact LocalFlatnessCriterion.tensor_eq_zero_of_forall_mem_pow_smul_top A B M I hIB J x
    (LocalFlatnessCriterion.mem_pow_smul_top_of_rTensor_eq_zero (LocalFlatnessCriterion.rTensor_subtype_injective_of_lift_injective hT) J x hx)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
