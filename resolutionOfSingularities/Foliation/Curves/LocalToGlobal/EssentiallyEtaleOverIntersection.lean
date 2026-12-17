import Foliation.Curves.LocalToGlobal.IntersectionWithSubfieldNoetherian
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Algebra.UnramifiedOverNormalEtale

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Core

variable {K : IntermediateField k E} {Kt Kp : IntermediateField K E} (hle : Kp ≤ Kt) (St : Subalgebra k E)

abbrev ringInfSubfield : Subalgebra k E := St ⊓ (Kp.restrictScalars k).toSubalgebra

def ringInfSubfieldToSubfield : ringInfSubfield (Kp := Kp) St →+* Kp where
  toFun x := ⟨x, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

include hle in

def ringInfSubfieldToKtil : ringInfSubfield (Kp := Kp) St →+* Kt where
  toFun x := ⟨x, hle x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Core

section Main

variable {K : IntermediateField k E} {Kt Kp : IntermediateField K E} (hle : Kp ≤ Kt) (St : Subalgebra k E)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
include hle in
theorem essentiallyEtale_of_ringInfSubfield [CharZero k] [FiniteDimensional K Kt] [IsGalois K Kt]
    [IsLocalRing St] [IsIntegrallyClosed St]
    (hStKt : ∀ x ∈ St, x ∈ Kt)
    (hStfrac : ∀ x ∈ Kt, ∃ a ∈ St, ∃ b ∈ St, b ≠ 0 ∧ x = a / b)
    [IsNoetherianRing (ringInfSubfield (Kp := Kp) St)] [IsIntegrallyClosed (ringInfSubfield (Kp := Kp) St)]
    [IsLocalRing (ringInfSubfield (Kp := Kp) St)]
    (hSpfrac : ∀ x ∈ Kp, ∃ a ∈ ringInfSubfield (Kp := Kp) St, ∃ b ∈ ringInfSubfield (Kp := Kp) St, b ≠ 0 ∧ x = a / b)
    (R1 : Subalgebra k E) (hR1 : R1 ≤ ringInfSubfield (Kp := Kp) St)
    (hdag : ∀ z ∈ St, ∃ a b : E, a ∈ Kt ∧ IsIntegral R1 a ∧ b ∈ Kt ∧ IsIntegral R1 b ∧ b ≠ 0 ∧ b⁻¹ ∈ St ∧
      z = a / b)
    (hinert : ∀ σ : Kt ≃ₐ[K] Kt, (∀ x ∈ Kp, galoisImage σ x = x) → (∀ s, s ∈ St ↔ galoisImage σ s ∈ St) →
      (∀ s ∈ St, galoisImage σ s - s = 0 ∨ (galoisImage σ s - s)⁻¹ ∉ St) → σ = 1) :
    letI := (Subalgebra.inclusion (inf_le_left : ringInfSubfield (Kp := Kp) St ≤ St)).toRingHom.toAlgebra
    IsLocalHom (algebraMap (ringInfSubfield (Kp := Kp) St) St) ∧ Algebra.EssentiallyEtale (ringInfSubfield (Kp := Kp) St) St := by
  classical
  set Sp := ringInfSubfield (Kp := Kp) St with hSpdef
  letI instSpSt : Algebra Sp St := (Subalgebra.inclusion (inf_le_left : Sp ≤ St)).toRingHom.toAlgebra
  letI : Algebra Sp Kp := (ringInfSubfieldToSubfield (Kp := Kp) St).toAlgebra
  letI : Algebra Kp Kt := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  letI : Algebra Sp Kt := (ringInfSubfieldToKtil hle St).toAlgebra
  letI : Module Kp Kt := Algebra.toModule
  letI : Module Sp Kt := Algebra.toModule
  letI : SMul Sp Kt := Algebra.toSMul
  haveI : IsScalarTower Sp Kt E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower Sp Kp Kt := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K Kp Kt := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing Sp Kp := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
      refine isUnit_iff_ne_zero.2 fun h => hy0 (Subtype.ext (congrArg Subtype.val h : _))
    · intro z
      obtain ⟨a, ha, b, hb, hb0, e⟩ := hSpfrac z z.2
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))⟩), ?_⟩
      apply Subtype.ext
      show (z : E) * b = a
      rw [e]; field_simp
    · intro x y h
      refine ⟨1, ?_⟩
      have h' := congrArg Subtype.val h
      have : (x : E) = y := h'
      rw [Subtype.ext this]
  haveI : FiniteDimensional Kp Kt := Module.Finite.right K Kp Kt
  haveI : IsGalois Kp Kt := IsGalois.tower_top_of_isGalois K Kp Kt
  haveI : CharZero Kp := charZero_of_injective_algebraMap (algebraMap ℚ Kp).injective

  have hintE : ∀ x : Kt, IsIntegral Sp x → IsIntegral Sp (x : E) := by
    intro x hx
    exact hx.map (IsScalarTower.toAlgHom Sp Kt E)
  have hICSt : ∀ x : Kt, IsIntegral Sp x → (x : E) ∈ St := fun x hx =>
    mem_of_isIntegral_of_isIntegrallyClosed St (hStfrac x x.2) (isIntegral_of_subalgebra_le inf_le_left (hintE x hx))

  let IC := integralClosure Sp Kt
  let g : IC →+* St :=
    { toFun := fun x => ⟨((x : Kt) : E), hICSt x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hg : ∀ x : IC, ((g x : St) : E) = ((x : Kt) : E) := fun _ => rfl
  let NN : Ideal IC := (maximalIdeal St).comap g
  haveI : NN.IsPrime := Ideal.comap_isPrime _ _

  have hICmap : ∀ σ : Kt ≃ₐ[Kp] Kt, ∀ x : Kt, IsIntegral Sp x → IsIntegral Sp (σ x) := fun σ x hx =>
    hx.map (σ.toAlgHom.restrictScalars Sp)
  let I : Subgroup (Kt ≃ₐ[Kp] Kt) :=
    { carrier := {σ | ∀ x y : IC, (y : Kt) = σ (x : Kt) → y - x ∈ NN}
      mul_mem' := by
        intro σ τ hσ hτ x y hy
        let z : IC := ⟨τ (x : Kt), hICmap τ _ x.2⟩
        have h1 := hσ z y (by rw [hy]; rfl)
        have h2 := hτ x z rfl
        have : y - x = (y - z) + (z - x) := by ring
        rw [this]; exact NN.add_mem h1 h2
      one_mem' := by
        intro x y hy
        have : y = x := Subtype.ext hy
        rw [this, sub_self]; exact NN.zero_mem
      inv_mem' := by
        intro σ hσ x y hy
        have hx : (x : Kt) = σ (y : Kt) := by
          rw [hy]; show (x : Kt) = σ (σ⁻¹ (x : Kt))
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        have := hσ y x hx
        have e : y - x = -(x - y) := by ring
        rw [e]; exact NN.neg_mem this }

  have hIC_of : ∀ a : E, (ha : a ∈ Kt) → IsIntegral R1 a → IsIntegral Sp (⟨a, ha⟩ : Kt) := fun a ha hi =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom Sp Kt E) Subtype.val_injective).1 (isIntegral_of_subalgebra_le hR1 hi)
  have hmaxE : ∀ {x : E} (hx : x ∈ St), (⟨x, hx⟩ : St) ∈ maximalIdeal St → x = 0 ∨ x⁻¹ ∉ St := by
    intro x hx hm
    by_cases h0 : x = 0
    · exact Or.inl h0
    right; intro hi
    apply (mem_maximalIdeal _).1 hm
    exact ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

  have hkey : ∀ σ ∈ I, ∀ s (hs : s ∈ St), ∃ h : galoisImage (σ.restrictScalars K) s ∈ St,
      (⟨galoisImage (σ.restrictScalars K) s - s, St.sub_mem h hs⟩ : St) ∈ maximalIdeal St := by
    intro σ hσ s hs
    obtain ⟨a, b, haK, ha, hbK, hb, hb0, hbi, rfl⟩ := hdag s hs
    have hd : ∀ (c : E) (hcK : c ∈ Kt) (hc : IsIntegral R1 c),
        ∃ h : (σ ⟨c, hcK⟩ : E) - c ∈ St, (⟨_, h⟩ : St) ∈ maximalIdeal St := by
      intro c hcK hc
      let x : IC := ⟨⟨c, hcK⟩, hIC_of c hcK hc⟩
      let y : IC := ⟨σ ⟨c, hcK⟩, hICmap σ _ (hIC_of c hcK hc)⟩
      have hyx := hσ x y rfl
      exact ⟨(g (y - x)).2, hyx⟩
    obtain ⟨hda, hdam⟩ := hd a haK ha
    obtain ⟨hdb, hdbm⟩ := hd b hbK hb
    have hbS : b ∈ St := hICSt ⟨b, hbK⟩ (hIC_of b hbK hb)
    have haS : a ∈ St := hICSt ⟨a, haK⟩ (hIC_of a haK ha)
    have hσaS : (σ ⟨a, haK⟩ : E) ∈ St := by
      have : (σ ⟨a, haK⟩ : E) = ((σ ⟨a, haK⟩ : E) - a) + a := by ring
      rw [this]; exact St.add_mem hda haS
    have hσbS : (σ ⟨b, hbK⟩ : E) ∈ St := by
      have : (σ ⟨b, hbK⟩ : E) = ((σ ⟨b, hbK⟩ : E) - b) + b := by ring
      rw [this]; exact St.add_mem hdb hbS

    have hbU : IsUnit (⟨b, hbS⟩ : St) :=
      ⟨⟨⟨b, hbS⟩, ⟨b⁻¹, hbi⟩, Subtype.ext (mul_inv_cancel₀ hb0), Subtype.ext (inv_mul_cancel₀ hb0)⟩, rfl⟩
    have hσbU : IsUnit (⟨(σ ⟨b, hbK⟩ : E), hσbS⟩ : St) := by
      have e : (⟨(σ ⟨b, hbK⟩ : E), hσbS⟩ : St) = ⟨b, hbS⟩ + ⟨_, hdb⟩ := Subtype.ext (by
        show (σ ⟨b, hbK⟩ : E) = b + ((σ ⟨b, hbK⟩ : E) - b); ring)
      rw [e]
      by_contra hnu
      have h1 : (⟨b, hbS⟩ + ⟨_, hdb⟩ : St) ∈ maximalIdeal St := (mem_maximalIdeal _).2 hnu
      have h2 : (⟨b, hbS⟩ : St) ∈ maximalIdeal St := by
        have e2 : (⟨b, hbS⟩ : St) = (⟨b, hbS⟩ + ⟨_, hdb⟩) - ⟨_, hdb⟩ := by ring
        rw [e2]; exact (maximalIdeal St).sub_mem h1 hdbm
      exact (mem_maximalIdeal _).1 h2 hbU
    have h1u : (σ ⟨b, hbK⟩ : E) * ((hσbU.unit⁻¹ : (↥St)ˣ) : St) = 1 :=
      congrArg Subtype.val hσbU.mul_val_inv
    have hσb0 : (σ ⟨b, hbK⟩ : E) ≠ 0 := left_ne_zero_of_mul_eq_one h1u
    have hσbi : (σ ⟨b, hbK⟩ : E)⁻¹ ∈ St := by
      rw [← eq_inv_of_mul_eq_one_right h1u]; exact Subtype.mem _

    have hsK : a / b ∈ Kt := div_mem haK hbK
    have hgal : galoisImage (σ.restrictScalars K) (a / b) = (σ ⟨a, haK⟩ : E) / (σ ⟨b, hbK⟩ : E) := by
      rw [show a / b = ((⟨a, haK⟩ / ⟨b, hbK⟩ : Kt) : E) from rfl, galoisImage_coe, AlgEquiv.restrictScalars_apply,
        map_div₀]
      rfl
    have hmemS : galoisImage (σ.restrictScalars K) (a / b) ∈ St := by
      rw [hgal, div_eq_mul_inv]; exact St.mul_mem hσaS hσbi
    refine ⟨hmemS, ?_⟩
    have hdiff : galoisImage (σ.restrictScalars K) (a / b) - a / b =
        (((σ ⟨a, haK⟩ : E) - a) * b - a * ((σ ⟨b, hbK⟩ : E) - b)) * (b⁻¹ * (σ ⟨b, hbK⟩ : E)⁻¹) := by
      rw [hgal]; field_simp; ring
    have : (⟨galoisImage (σ.restrictScalars K) (a / b) - a / b, St.sub_mem hmemS hs⟩ : St) =
        ((⟨_, hda⟩ : St) * ⟨b, hbS⟩ - ⟨a, haS⟩ * ⟨_, hdb⟩) * (⟨b⁻¹, hbi⟩ * ⟨_, hσbi⟩) :=
      Subtype.ext hdiff
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hdam) (Ideal.mul_mem_left _ _ hdbm))
  have hItriv : ∀ σ ∈ I, σ = 1 := by
    intro σ hσ
    have hfixKp : ∀ x ∈ Kp, galoisImage (σ.restrictScalars K) x = x := by
      intro x hx
      have hc := σ.commutes ⟨x, hx⟩
      have e : (algebraMap Kp Kt ⟨x, hx⟩) = ⟨x, hle hx⟩ := rfl
      rw [e] at hc
      rw [show x = ((⟨x, hle hx⟩ : Kt) : E) from rfl, galoisImage_coe, AlgEquiv.restrictScalars_apply, hc]
    have hpres : ∀ s, s ∈ St ↔ galoisImage (σ.restrictScalars K) s ∈ St := by
      intro s
      constructor
      · intro hs; exact (hkey σ hσ s hs).1
      · intro hs
        by_cases hsK : s ∈ Kt
        · have h2 := (hkey σ⁻¹ (I.inv_mem hσ) _ hs).1
          have hone : (σ⁻¹).restrictScalars K * σ.restrictScalars K = 1 := by
            ext y
            show ((σ⁻¹ (σ y) : Kt) : E) = y
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          rw [galoisImage_galoisImage _ _ hsK, hone] at h2
          rwa [show s = ((⟨s, hsK⟩ : Kt) : E) from rfl, galoisImage_coe, AlgEquiv.one_apply] at h2
        · have : galoisImage (σ.restrictScalars K) s = s := by unfold galoisImage; rw [dif_neg hsK]
          rwa [this] at hs
    have hres : ∀ s ∈ St, galoisImage (σ.restrictScalars K) s - s = 0 ∨ (galoisImage (σ.restrictScalars K) s - s)⁻¹ ∉ St :=
      fun s hs => hmaxE _ (hkey σ hσ s hs).2
    have h1 := hinert _ hfixKp hpres hres
    ext y
    have := congrArg (fun f : Kt ≃ₐ[K] Kt => f y) h1
    simp only [AlgEquiv.restrictScalars_apply] at this
    rw [this]
    rfl
  have hIbot : I = ⊥ := (Subgroup.eq_bot_iff_forall I).2 hItriv

  have hE30 := Algebra.unramifiedIffLeInertiaField Sp Kp Kt NN I (fun σ => Iff.rfl) ⊤
  have hunr := hE30.1 (by rw [hIbot, IntermediateField.fixedField_bot])
  set B := Algebra.integralClosureIn Sp (⊤ : IntermediateField Kp Kt) with hBdef
  have incB : B ≤ IC := inf_le_left
  set q : Ideal B := NN.comap (Subalgebra.inclusion incB) with hqdef
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  let h0 : B →+* St := g.comp (Subalgebra.inclusion incB).toRingHom
  have hh0 : ∀ x : B, ((h0 x : St) : E) = (((x : Kt) : E)) := fun _ => rfl
  have hunits : ∀ y : q.primeCompl, IsUnit (h0 y) := by
    rintro ⟨y, hy⟩
    by_contra hnu
    exact hy ((mem_maximalIdeal _).2 hnu)
  let φ : Localization.AtPrime q →+* St := IsLocalization.lift hunits
  have hφinj : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff hunits).2 fun x y => ?_
    have hinjB : Function.Injective (algebraMap B (Localization.AtPrime q)) :=
      IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors q)
    constructor
    · intro h; rw [hinjB h]
    · intro h
      have : x = y := Subtype.ext (Subtype.ext (by
        have := congrArg Subtype.val h; rwa [hh0, hh0] at this))
      rw [this]
  have hφsurj : Function.Surjective φ := by
    intro z
    obtain ⟨a, b, haK, ha, hbK, hb, hb0, hbi, e⟩ := hdag z z.2
    have haB : (⟨a, haK⟩ : Kt) ∈ B := Algebra.mem_integralClosureIn.2 ⟨hIC_of a haK ha, trivial⟩
    have hbB : (⟨b, hbK⟩ : Kt) ∈ B := Algebra.mem_integralClosureIn.2 ⟨hIC_of b hbK hb, trivial⟩
    have hbq : (⟨_, hbB⟩ : B) ∈ q.primeCompl := by
      intro hq
      have hm : h0 ⟨_, hbB⟩ ∈ maximalIdeal St := hq
      apply (mem_maximalIdeal _).1 hm
      exact ⟨⟨h0 ⟨_, hbB⟩, ⟨b⁻¹, hbi⟩, Subtype.ext (mul_inv_cancel₀ hb0), Subtype.ext (inv_mul_cancel₀ hb0)⟩, rfl⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q) (⟨_, haB⟩ : B) ⟨_, hbq⟩, ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    apply Subtype.ext
    show a = b * (z : E)
    rw [e]; field_simp
  let eφ : Localization.AtPrime q ≃+* St := RingEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  let e : Localization.AtPrime q ≃ₐ[Sp] St := AlgEquiv.ofRingEquiv (f := eφ) (fun r => by
    show φ (algebraMap Sp (Localization.AtPrime q) r) = _
    rw [IsScalarTower.algebraMap_apply Sp B (Localization.AtPrime q), IsLocalization.lift_eq]
    rfl)
  haveI hunr' : Algebra.FormallyUnramified Sp (Localization.AtPrime q) := hunr
  haveI : Algebra.FormallyUnramified Sp St := Algebra.FormallyUnramified.of_equiv e

  haveI : FiniteDimensional Kp (⊤ : IntermediateField Kp Kt) := inferInstance
  haveI hfinB : Module.Finite Sp B := Algebra.integralClosureFiniteCharZero Sp Kp Kt ⊤
  haveI : Algebra.EssFiniteType Sp B := inferInstance
  haveI : Algebra.EssFiniteType B (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  haveI : Algebra.EssFiniteType Sp (Localization.AtPrime q) := Algebra.EssFiniteType.comp Sp B _
  haveI : Algebra.EssFiniteType Sp St := (Algebra.EssFiniteType.iff_of_algEquiv e).1 inferInstance

  have hFinv : ∀ x ∈ (Kp.restrictScalars k).toSubalgebra, x ≠ 0 → x⁻¹ ∈ (Kp.restrictScalars k).toSubalgebra :=
    fun x hx _ => (show x⁻¹ ∈ Kp from inv_mem hx)
  haveI hloc : IsLocalHom (algebraMap Sp St) :=
    ⟨fun a ha => (isUnit_inf_intermediateField_iff St _ hFinv a).2 ha⟩
  refine ⟨hloc, ?_⟩
  exact Algebra.unramifiedOverNormalIsEssentiallyEtale Sp St (fun x y h => Subtype.ext (congrArg Subtype.val h : _)) hloc
    inferInstance inferInstance

end Main

end Foliation.Curves.LocalToGlobal
