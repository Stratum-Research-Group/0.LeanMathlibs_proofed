import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterionFormulation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
open IsLocalRing TensorProduct

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace MiracleFlatness

noncomputable def equivOfSurjectiveOfKerEq {R B X Y : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (p : B →ₗ[R] X) (q : B →ₗ[R] Y) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : LinearMap.ker p = LinearMap.ker q) : X ≃ₗ[R] Y :=
  (p.quotKerEquivOfSurjective hp).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h ≪≫ₗ q.quotKerEquivOfSurjective hq

theorem not_isUnit_mk_of_mem_maximalIdeal {B : Type*} [CommRing B] [IsLocalRing B] (K : Ideal B) (hK : K ≤ maximalIdeal B)
    {x : B} (hx : x ∈ maximalIdeal B) : ¬ IsUnit (Ideal.Quotient.mk K x) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk K), Ideal.Quotient.eq] at hy
  have h1 : x * y - 1 ∈ maximalIdeal B := hK hy
  have h2 : x * y ∈ maximalIdeal B := Ideal.mul_mem_right y _ hx
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h2 h1))

theorem isLocalRing_quotient_of_le_maximalIdeal {B : Type*} [CommRing B] [IsLocalRing B] (K : Ideal B) (hK : K ≤ maximalIdeal B) :
    IsLocalRing (B ⧸ K) := by
  have : Nontrivial (B ⧸ K) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hK)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective

theorem mk_mem_maximalIdeal_quotient {B : Type*} [CommRing B] [IsLocalRing B] (K : Ideal B) (hK : K ≤ maximalIdeal B)
    {x : B} (hx : x ∈ maximalIdeal B) :
    letI := isLocalRing_quotient_of_le_maximalIdeal K hK; Ideal.Quotient.mk K x ∈ maximalIdeal (B ⧸ K) := by
  letI := isLocalRing_quotient_of_le_maximalIdeal K hK
  exact (mem_maximalIdeal _).2 (not_isUnit_mk_of_mem_maximalIdeal K hK hx)

theorem isLocalHom_algebraMap_quotient {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] (K : Ideal B) (hK : K ≤ maximalIdeal B) :
    IsLocalHom (algebraMap A (B ⧸ K)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal A := (mem_maximalIdeal _).2 hna
  have := not_isUnit_mk_of_mem_maximalIdeal K hK (map_nonunit (algebraMap A B) a hm)
  rw [Ideal.Quotient.mk_algebraMap] at this
  exact this ha

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

theorem injective_lift_lsmul_of_isSMulRegular [IsNoetherianRing A] [Module.Flat A B] (I : Ideal A) (f : B)
    (hf : IsSMulRegular (B ⧸ I.map (algebraMap A B)) f) :
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul A (B ⧸ Ideal.span {f})).comp I.subtype)) := by
  set J := I.map (algebraMap A B)
  let π : B →ₗ[A] B ⧸ Ideal.span {f} := (Ideal.Quotient.mkₐ A (Ideal.span {f})).toLinearMap
  let μ : B →ₗ[A] B := LinearMap.mulLeft A f
  let uB := TensorProduct.lift ((LinearMap.lsmul A B).comp I.subtype)
  let uM := TensorProduct.lift ((LinearMap.lsmul A (B ⧸ Ideal.span {f})).comp I.subtype)
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective A _
  have hex : Function.Exact μ π := by
    intro y
    constructor
    · intro hy
      have : y ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.1 hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 this
      exact ⟨c, by simp [μ, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      simp [π, μ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have nat1 : ∀ s, uM (π.lTensor I s) = π (uB s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [uM, uB, π]
    | add x y hx hy => simp only [map_add, hx, hy]
  have nat2 : ∀ s, uB (μ.lTensor I s) = μ (uB s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [uB, μ, mul_smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrange : ∀ s, uB s ∈ J := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [uB, lift.tmul, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.lsmul_apply]
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ a.2)
    | add x y hx hy => rw [map_add]; exact J.add_mem hx hy
  have hsurj : ∀ c ∈ J, ∃ s, uB s = c := by
    intro c hc
    have hc' : c ∈ I • (⊤ : Submodule A B) := by rw [Ideal.smul_top_eq_map]; exact hc
    refine Submodule.smul_induction_on hc' (p := fun c => ∃ s, uB s = c) ?_ ?_
    · intro a ha b _
      exact ⟨⟨a, ha⟩ ⊗ₜ b, by simp [uB]⟩
    · rintro x y ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, map_add _ _ _⟩
  have hinj : Function.Injective uB :=
    Module.Flat.iff_lift_lsmul_comp_subtype_injective.1 inferInstance (IsNoetherian.noetherian I)
  have hz : π ∘ₗ μ = 0 := LinearMap.ext fun y => (hex _).2 ⟨y, rfl⟩
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective I hπ t
  have h1 : π (uB s) = 0 := by rw [← nat1]; exact ht
  obtain ⟨c, hc⟩ := (hex (uB s)).1 h1
  have hcJ : c ∈ J := by
    have : (Ideal.Quotient.mk J c) = 0 := hf (by
      show f • Ideal.Quotient.mk J c = f • 0
      rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      have : f * c = uB s := hc
      rw [this]; exact hrange s)
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  obtain ⟨s', hs'⟩ := hsurj c hcJ
  have hss : s = μ.lTensor I s' := hinj (by rw [nat2, hs', hc])
  rw [hss, ← LinearMap.lTensor_comp_apply, hz, LinearMap.lTensor_zero, LinearMap.zero_apply]

end MiracleFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
