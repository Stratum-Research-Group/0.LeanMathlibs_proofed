import Foliation.Curves.Local.Derivations.HenselizationNormalAlgebra

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def localizedAdjoinNormOne (S : Subalgebra k Ω) (η : Ω) : Subalgebra k Ω where
  carrier := {x | ∃ P Q : Polynomial S, ‖aeval η Q‖ = 1 ∧ x = aeval η P / aeval η Q}
  mul_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    refine ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    have h1' : aeval η Q1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have h2' : aeval η Q2 ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], ?_⟩
    simp only [_root_.map_add, _root_.map_mul]
    field_simp
  algebraMap_mem' c := ⟨C (algebraMap k S c), 1, by simp, by simp⟩

theorem aeval_mem_localizedAdjoinNormOne (S : Subalgebra k Ω) (η : Ω) (P : Polynomial S) : aeval η P ∈ localizedAdjoinNormOne S η :=
  ⟨P, 1, by simp, by simp⟩

theorem subset_localizedAdjoinNormOne (S : Subalgebra k Ω) (η : Ω) : (S : Set Ω) ⊆ localizedAdjoinNormOne S η := fun s hs => by
  simpa using aeval_mem_localizedAdjoinNormOne S η (C ⟨s, hs⟩)

theorem inv_mem_localizedAdjoinNormOne (A : Subalgebra k Ω) (η : Ω) {x : Ω} (hx : x ∈ localizedAdjoinNormOne A η) (h1 : ‖x‖ = 1) :
    x⁻¹ ∈ localizedAdjoinNormOne A η := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  have hP : ‖aeval η P‖ = 1 := by rw [norm_div, hQ, div_one] at h1; exact h1
  exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem norm_aeval_le_one_of_norm_le_one' (A : Subalgebra k Ω) (hA1 : ∀ a ∈ A, ‖a‖ ≤ 1) (P : Polynomial A) {η : Ω}
    (hη : ‖η‖ ≤ 1) : ‖aeval η P‖ ≤ 1 := by
  rw [aeval_def, ← eval_map]
  apply polynomial_norm_eval_le_one_of_norm_le_one _ hη
  intro i; rw [coeff_map]; exact hA1 _ (P.coeff i).2

theorem isIntegrallyClosed_localizedAdjoinNormOne [CharZero k] (A : Subalgebra k Ω) (hA1 : ∀ a ∈ A, ‖a‖ ≤ 1)
    [IsIntegrallyClosed A] {η : Ω} (hη1 : ‖η‖ ≤ 1) (G : Polynomial A) (hGm : G.Monic)
    (hGη : aeval η G = 0) (hG' : ‖aeval η (derivative G)‖ = 1) :
    IsIntegrallyClosed (localizedAdjoinNormOne A η) := by
  classical
  rw [isIntegrallyClosed_subalgebra_iff]
  rintro x ⟨a, ha, b, hb, hx⟩ hint
  letI : Algebra A (fractionFieldIn A) := (toFractionFieldIn A).toAlgebra
  haveI : IsFractionRing A (fractionFieldIn A) := isFractionRing_fractionFieldIn A
  let K := fractionFieldIn A
  let L := IntermediateField.adjoin K {η}
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcomp : (algebraMap K Ω).comp (algebraMap A K) = algebraMap A Ω := RingHom.ext fun _ => rfl
  have hηA : IsIntegral A η := ⟨G, hGm, by rw [← aeval_def]; exact hGη⟩
  have hηK : IsIntegral K η := by
    refine ⟨G.map (algebraMap A K), hGm.map _, ?_⟩
    rw [eval₂_map, hcomp, ← aeval_def]; exact hGη
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hηK
  let x0 : L := IntermediateField.AdjoinSimple.gen K η
  let ψL : L →ₐ[A] Ω :=
    { toFun := fun z => (z : Ω), map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hψ : ∀ z : L, ψL z = (z : Ω) := fun _ => rfl
  have hψinj : Function.Injective ψL := fun a b h => Subtype.ext h
  have hψx0 : ψL x0 = η := rfl
  have hgen : Algebra.adjoin K {x0} = ⊤ := by
    apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, IntermediateField.range_val, Set.image_singleton]
    exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hηK.isAlgebraic).symm
  have haevalψ : ∀ P : Polynomial A, ψL (aeval x0 P) = aeval η P := by
    intro P; rw [← aeval_algHom_apply, hψx0]
  have hAx0 : IsIntegral A x0 := by
    refine ⟨G, hGm, ?_⟩
    rw [← aeval_def]
    apply hψinj
    rw [haevalψ, hGη, _root_.map_zero]

  let R₀ : Subalgebra A Ω := Algebra.adjoin A {η}
  have hR₀ : ∀ z, z ∈ R₀ ↔ ∃ P : Polynomial A, aeval η P = z := by
    intro z; show z ∈ Algebra.adjoin A {η} ↔ _
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
  have hR₀loc : ∀ z ∈ R₀, z ∈ localizedAdjoinNormOne A η := by
    intro z hz; obtain ⟨P, rfl⟩ := (hR₀ z).mp hz; exact aeval_mem_localizedAdjoinNormOne A η P
  obtain ⟨d, ⟨hdR, hd1⟩, hdint⟩ := exists_mul_isIntegral_of_isIntegral R₀ (localizedAdjoinNormOne A η) {s | s ∈ R₀ ∧ ‖s‖ = 1}
    ⟨R₀.one_mem, norm_one⟩
    (fun a ha b hb => ⟨R₀.mul_mem ha.1 hb.1, by rw [norm_mul, ha.2, hb.2, one_mul]⟩)
    (fun d hd => hd.1)
    (fun r hr => by
      obtain ⟨P, Q, hQ, rfl⟩ := hr
      have hQ0 : aeval η Q ≠ 0 := by intro h; rw [h, norm_zero] at hQ; exact zero_ne_one hQ
      refine ⟨aeval η Q, ⟨(hR₀ _).mpr ⟨Q, rfl⟩, hQ⟩, ?_⟩
      rw [mul_div_cancel₀ _ hQ0]; exact (hR₀ _).mpr ⟨P, rfl⟩)
    hint
  haveI : Algebra.IsIntegral A R₀ :=
    Algebra.IsIntegral.adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hηA)
  have hyA : IsIntegral A (d * x) := isIntegral_trans (R := A) (A := R₀) _ hdint

  have hlocL : ∀ z ∈ localizedAdjoinNormOne A η, z ∈ L := by
    rintro z ⟨P, Q, _, rfl⟩
    rw [← haevalψ P, ← haevalψ Q, hψ, hψ, ← IntermediateField.coe_div]
    exact SetLike.coe_mem _
  have hyL : d * x ∈ L := by
    rw [hx]
    exact L.mul_mem (hlocL d (hR₀loc d hdR)) (L.div_mem (hlocL a ha) (hlocL b hb))
  have hyLint : IsIntegral A (⟨d * x, hyL⟩ : L) :=
    (isIntegral_algHom_iff ψL hψinj).mp hyA
  have hcm := aeval_derivative_minpoly_mul_mem_adjoin hgen hAx0 hyLint
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hAx0, derivative_map,
    aeval_map_algebraMap] at hcm

  set mA := minpoly A x0
  have hmem : aeval η (derivative mA) * (d * x) ∈ localizedAdjoinNormOne A η := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hcm
    obtain ⟨P, hP⟩ := hcm
    have := congrArg ψL hP
    rw [haevalψ, _root_.map_mul, haevalψ] at this
    have e2 : ψL ⟨d * x, hyL⟩ = d * x := rfl
    rw [e2] at this
    rw [← this]; exact aeval_mem_localizedAdjoinNormOne A η P

  have hinjAL : Function.Injective (algebraMap A L) := fun a b h => by
    have := congrArg ψL h
    rw [ψL.commutes, ψL.commutes] at this
    exact Subtype.ext this
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinjAL
  letI : Module.IsTorsionFree A L := ⟨fun a ha u v huv => by
    have ha' : algebraMap A L a ≠ 0 := fun h => (isRegular_iff_ne_zero.mp ha) (hinjAL (h.trans (map_zero _).symm))
    exact mul_left_cancel₀ ha' (by simpa only [Algebra.smul_def] using huv)⟩
  have hdvd : mA ∣ G := by
    apply minpoly.isIntegrallyClosed_dvd hAx0
    apply hψinj; rw [haevalψ, hGη, _root_.map_zero]
  obtain ⟨h, hGh⟩ := hdvd
  have hmη : aeval η mA = 0 := by rw [← haevalψ, minpoly.aeval, _root_.map_zero]
  have hG'e : aeval η (derivative G) = aeval η (derivative mA) * aeval η h := by
    rw [hGh, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, hmη, zero_mul, add_zero]
  have hf1 : ‖aeval η (derivative mA)‖ = 1 := by
    have h1 := norm_aeval_le_one_of_norm_le_one' A hA1 (derivative mA) hη1
    have h2 := norm_aeval_le_one_of_norm_le_one' A hA1 h hη1
    rw [hG'e, norm_mul] at hG'
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have : ‖aeval η (derivative mA)‖ * ‖aeval η h‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
    linarith

  have hud : aeval η (derivative mA) * d ∈ localizedAdjoinNormOne A η :=
    (localizedAdjoinNormOne A η).mul_mem (aeval_mem_localizedAdjoinNormOne A η _) (hR₀loc d hdR)
  have hud1 : ‖aeval η (derivative mA) * d‖ = 1 := by rw [norm_mul, hf1, hd1, one_mul]
  have hud0 : aeval η (derivative mA) * d ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hud1; exact zero_ne_one hud1
  have e : x = (aeval η (derivative mA) * (d * x)) * (aeval η (derivative mA) * d)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hud0]; ring
  rw [e]
  exact (localizedAdjoinNormOne A η).mul_mem hmem (inv_mem_localizedAdjoinNormOne A η hud hud1)

end Foliation.Curves.Local.Derivations
