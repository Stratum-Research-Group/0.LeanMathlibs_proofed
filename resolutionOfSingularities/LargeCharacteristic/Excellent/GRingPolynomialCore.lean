import LargeCharacteristic.Excellent.GRingPolynomialBasics
import LargeCharacteristic.Excellent.GRingPolynomialReduction
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Excellent.RegularityTools

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Core

variable (R : Type u) [CommRing R] {B : Type u} [CommRing B] [Algebra R B] (q : Ideal B) [q.IsPrime]

abbrev gRingPolynomialBase : Ideal R := q.comap (algebraMap R B)

abbrev gRingPolynomialO : Type u := Localization.AtPrime (gRingPolynomialBase R q)

abbrev gRingPolynomialC : Type u :=
  AdicCompletion (maximalIdeal (gRingPolynomialO R q)) (gRingPolynomialO R q)

abbrev gRingPolynomialE : Type u := TensorProduct R B (gRingPolynomialC R q)

variable (A : Type u) [CommRing A] [Algebra B A] [IsLocalization.AtPrime A q] [IsLocalRing A]

def gRingPolynomialOA : gRingPolynomialO R q →+* A :=
  IsLocalization.lift (M := (gRingPolynomialBase R q).primeCompl)
    (g := (algebraMap B A).comp (algebraMap R B)) fun s =>
      IsLocalization.map_units A (⟨algebraMap R B s, s.2⟩ : q.primeCompl)

theorem gRingPolynomialOA_algebraMap (r : R) :
    gRingPolynomialOA R q A (algebraMap R (gRingPolynomialO R q) r) =
      algebraMap B A (algebraMap R B r) := by
  rw [gRingPolynomialOA, IsLocalization.lift_eq, RingHom.comp_apply]

theorem gRingPolynomialOA_isLocalHom : IsLocalHom (gRingPolynomialOA R q A) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (gRingPolynomialBase R q).primeCompl a
  rw [gRingPolynomialOA, IsLocalization.lift_mk'] at ha
  have hr : IsUnit (algebraMap B A (algebraMap R B r)) := by
    have := (IsUnit.mul_iff.1 ha).1
    simpa using this
  have hrq : algebraMap R B r ∉ q := by
    intro h
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A q] at h
    exact (mem_maximalIdeal _).1 h hr
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (gRingPolynomialO R q) (gRingPolynomialBase R q)
    r s).2 hrq

instance gRingPolynomialO_isNoetherianRing [IsNoetherianRing R] :
    IsNoetherianRing (gRingPolynomialO R q) :=
  IsLocalization.isNoetherianRing (gRingPolynomialBase R q).primeCompl _ inferInstance

theorem gRingPolynomial_maximalIdeal_C [IsNoetherianRing R] :
    maximalIdeal (gRingPolynomialC R q) =
      (gRingPolynomialBase R q).map (algebraMap R (gRingPolynomialC R q)) := by
  rw [AdicCompletion.maximalIdeal_eq_map,
    IsScalarTower.algebraMap_eq R (gRingPolynomialO R q) (gRingPolynomialC R q), ← Ideal.map_map,
    Localization.AtPrime.map_eq_maximalIdeal]

def gRingPolynomialResC [IsNoetherianRing R] :
    ResidueField (gRingPolynomialO R q) ≃+* ResidueField (gRingPolynomialC R q) :=
  RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective (gRingPolynomialO R q))

def gRingPolynomialChi [IsNoetherianRing R] : gRingPolynomialC R q →+* ResidueField A :=
  have := gRingPolynomialOA_isLocalHom R q A
  (ResidueField.map (gRingPolynomialOA R q A)).comp
    ((gRingPolynomialResC R q).symm.toRingHom.comp (residue (gRingPolynomialC R q)))

theorem gRingPolynomialChi_algebraMap [IsNoetherianRing R] (r : R) :
      gRingPolynomialChi R q A (algebraMap R (gRingPolynomialC R q) r) =
      residue A (algebraMap B A (algebraMap R B r)) := by
  have := gRingPolynomialOA_isLocalHom R q A
  have h1 : residue (gRingPolynomialC R q) (algebraMap R (gRingPolynomialC R q) r) =
      gRingPolynomialResC R q (residue _ (algebraMap R (gRingPolynomialO R q) r)) := by
    rw [gRingPolynomialResC, RingEquiv.ofBijective_apply, ResidueField.map_residue,
      ← IsScalarTower.algebraMap_apply]
  simp only [gRingPolynomialChi, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, h1, RingEquiv.symm_apply_apply, ResidueField.map_residue,
    gRingPolynomialOA_algebraMap]

theorem gRingPolynomialChi_exists [IsNoetherianRing R] (c : gRingPolynomialC R q) :
    ∃ o : gRingPolynomialO R q, c - algebraMap _ _ o ∈ maximalIdeal (gRingPolynomialC R q) := by
  obtain ⟨z, hz⟩ := (gRingPolynomialResC R q).surjective (residue _ c)
  obtain ⟨o, rfl⟩ := residue_surjective z
  refine ⟨o, ?_⟩
  rw [gRingPolynomialResC, RingEquiv.ofBijective_apply, ResidueField.map_residue] at hz
  rw [← residue_eq_zero_iff, map_sub, hz, sub_self]

def gRingPolynomialTheta [IsNoetherianRing R] : gRingPolynomialE R q →+* ResidueField A :=
  letI : Algebra R (ResidueField A) :=
    ((residue A).comp ((algebraMap B A).comp (algebraMap R B))).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ toRingHom := (residue A).comp (algebraMap B A), commutes' := fun _ => rfl } :
      B →ₐ[R] ResidueField A)
    ({ toRingHom := gRingPolynomialChi R q A,
       commutes' := fun r => gRingPolynomialChi_algebraMap R q A r } :
      gRingPolynomialC R q →ₐ[R] ResidueField A)).toRingHom

theorem gRingPolynomialTheta_tmul [IsNoetherianRing R] (b : B) (c : gRingPolynomialC R q) :
      gRingPolynomialTheta R q A (b ⊗ₜ c) =
      residue A (algebraMap B A b) * gRingPolynomialChi R q A c := by
  rfl

theorem gRingPolynomial_decomp [IsNoetherianRing R] (e : gRingPolynomialE R q) :
    ∃ s : R, s ∉ gRingPolynomialBase R q ∧ ∃ b : B,
      algebraMap R (gRingPolynomialE R q) s * e - b ⊗ₜ[R] (1 : gRingPolynomialC R q) ∈
        (gRingPolynomialBase R q).map (algebraMap R (gRingPolynomialE R q)) := by
  set I := (gRingPolynomialBase R q).map (algebraMap R (gRingPolynomialE R q)) with hI
  have hR : (Algebra.TensorProduct.includeRight :
      gRingPolynomialC R q →ₐ[R] gRingPolynomialE R q).toRingHom.comp
      (algebraMap R (gRingPolynomialC R q)) = algebraMap R (gRingPolynomialE R q) :=
    RingHom.ext fun r => by rw [RingHom.comp_apply]; exact AlgHom.commutes _ r
  have hL : ∀ (s : R) (b : B), ((algebraMap R B s * b) ⊗ₜ[R] (1 : gRingPolynomialC R q) :
      gRingPolynomialE R q) = algebraMap R (gRingPolynomialE R q) s * (b ⊗ₜ 1) := by
    intro s b
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hmem : ∀ (b : B) (m : gRingPolynomialC R q), m ∈ maximalIdeal (gRingPolynomialC R q) →
      (b ⊗ₜ m : gRingPolynomialE R q) ∈ I := by
    intro b m hm
    rw [gRingPolynomial_maximalIdeal_C] at hm
    have h1 := Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : gRingPolynomialC R q →ₐ[R] gRingPolynomialE R q).toRingHom
      hm
    rw [Ideal.map_map, hR] at h1
    have h2 : (b ⊗ₜ m : gRingPolynomialE R q) = (b ⊗ₜ 1) * (1 ⊗ₜ m) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h2]
    exact I.mul_mem_left _ h1
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨1, (gRingPolynomialBase R q).primeCompl.one_mem, 0, by simp⟩
  | tmul b c =>
    obtain ⟨o, ho⟩ := gRingPolynomialChi_exists R q c
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (gRingPolynomialBase R q).primeCompl o
    refine ⟨s, s.2, algebraMap R B r * b, ?_⟩
    have hc : algebraMap R (gRingPolynomialC R q) (s : R) * c =
        algebraMap R (gRingPolynomialC R q) r + algebraMap R (gRingPolynomialC R q) (s : R) *
          (c - algebraMap (gRingPolynomialO R q) (gRingPolynomialC R q)
            (IsLocalization.mk' (gRingPolynomialO R q) r s)) := by
      have h3 : algebraMap R (gRingPolynomialC R q) (s : R) *
          algebraMap (gRingPolynomialO R q) (gRingPolynomialC R q)
            (IsLocalization.mk' (gRingPolynomialO R q) r s) =
          algebraMap R (gRingPolynomialC R q) r := by
        rw [IsScalarTower.algebraMap_apply R (gRingPolynomialO R q) (gRingPolynomialC R q),
          ← map_mul, IsLocalization.mk'_spec'_mk, ← IsScalarTower.algebraMap_apply]
      linear_combination h3
    have e1 : algebraMap R (gRingPolynomialE R q) (s : R) * (b ⊗ₜ c) =
        b ⊗ₜ (algebraMap R (gRingPolynomialC R q) (s : R) * c) := by
      rw [Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((algebraMap R B r * b) ⊗ₜ[R] (1 : gRingPolynomialC R q) : gRingPolynomialE R q) =
        b ⊗ₜ algebraMap R (gRingPolynomialC R q) r := by
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    have heq : algebraMap R (gRingPolynomialE R q) (s : R) * (b ⊗ₜ c) -
        (algebraMap R B r * b) ⊗ₜ[R] (1 : gRingPolynomialC R q) =
        b ⊗ₜ (algebraMap R (gRingPolynomialC R q) (s : R) *
          (c - algebraMap (gRingPolynomialO R q) (gRingPolynomialC R q)
            (IsLocalization.mk' (gRingPolynomialO R q) r s))) := by
      rw [e1, e2, ← TensorProduct.tmul_sub, hc, add_sub_cancel_left]
    rw [heq]
    exact hmem b _ (Ideal.mul_mem_left _ _ ho)
  | add e₁ e₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁, b₁, hb₁⟩ := h₁
    obtain ⟨s₂, hs₂, b₂, hb₂⟩ := h₂
    refine ⟨s₁ * s₂, fun h => ?_, algebraMap R B s₂ * b₁ + algebraMap R B s₁ * b₂, ?_⟩
    · rcases (inferInstance : (gRingPolynomialBase R q).IsPrime).mem_or_mem h with h | h
      · exact hs₁ h
      · exact hs₂ h
    · have heq : algebraMap R (gRingPolynomialE R q) (s₁ * s₂) * (e₁ + e₂) -
          (algebraMap R B s₂ * b₁ + algebraMap R B s₁ * b₂) ⊗ₜ[R] (1 : gRingPolynomialC R q) =
          algebraMap R (gRingPolynomialE R q) s₂ * (algebraMap R _ s₁ * e₁ -
            b₁ ⊗ₜ[R] (1 : gRingPolynomialC R q)) +
          algebraMap R (gRingPolynomialE R q) s₁ * (algebraMap R _ s₂ * e₂ -
            b₂ ⊗ₜ[R] (1 : gRingPolynomialC R q)) := by
        rw [TensorProduct.add_tmul, hL, hL, map_mul]
        ring
      rw [heq]
      exact I.add_mem (I.mul_mem_left _ hb₁) (I.mul_mem_left _ hb₂)
end Core

section Core

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {B : Type u} [CommRing B] [Algebra R B]
  (q : Ideal B) [q.IsPrime] (A : Type u) [CommRing A] [Algebra B A] [IsLocalization.AtPrime A q]
  [IsLocalRing A]

abbrev gRingPolynomialQ : Ideal (gRingPolynomialE R q) := RingHom.ker (gRingPolynomialTheta R q A)

instance gRingPolynomialQ_isPrime : (gRingPolynomialQ R q A).IsPrime := RingHom.ker_isPrime _

abbrev gRingPolynomialA2 : Type u := Localization.AtPrime (gRingPolynomialQ R q A)

theorem gRingPolynomial_algebraMap_B_E (b : B) :
    algebraMap B (gRingPolynomialE R q) b = b ⊗ₜ[R] (1 : gRingPolynomialC R q) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem gRingPolynomialTheta_algebraMap (b : B) :
    gRingPolynomialTheta R q A (algebraMap B (gRingPolynomialE R q) b) =
      residue A (algebraMap B A b) := by
  rw [gRingPolynomial_algebraMap_B_E, gRingPolynomialTheta_tmul, map_one, mul_one]

theorem gRingPolynomialQ_comap :
    (gRingPolynomialQ R q A).comap (algebraMap B (gRingPolynomialE R q)) = q := by
  ext b
  rw [Ideal.mem_comap, RingHom.mem_ker, gRingPolynomialTheta_algebraMap, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff A q]

theorem gRingPolynomial_base_le :
    (gRingPolynomialBase R q).map (algebraMap R (gRingPolynomialE R q)) ≤
      q.map (algebraMap B (gRingPolynomialE R q)) := by
  rw [IsScalarTower.algebraMap_eq R B (gRingPolynomialE R q), ← Ideal.map_map]
  exact Ideal.map_mono Ideal.map_comap_le

theorem gRingPolynomial_map_le_Q :
    q.map (algebraMap B (gRingPolynomialE R q)) ≤ gRingPolynomialQ R q A := by
  rw [Ideal.map_le_iff_le_comap, gRingPolynomialQ_comap]

theorem gRingPolynomial_algebraMap_R_E (s : R) :
    algebraMap R (gRingPolynomialE R q) s =
      algebraMap B (gRingPolynomialE R q) (algebraMap R B s) :=
  IsScalarTower.algebraMap_apply R B _ s

theorem gRingPolynomial_not_mem_Q {s : R} (hs : s ∉ gRingPolynomialBase R q) :
    algebraMap R (gRingPolynomialE R q) s ∉ gRingPolynomialQ R q A := by
  rw [gRingPolynomial_algebraMap_R_E, ← Ideal.mem_comap, gRingPolynomialQ_comap]
  exact hs

theorem gRingPolynomialQ_smul_mem {e : gRingPolynomialE R q} (he : e ∈ gRingPolynomialQ R q A) :
    ∃ s : R, s ∉ gRingPolynomialBase R q ∧
      algebraMap R (gRingPolynomialE R q) s * e ∈ q.map (algebraMap B (gRingPolynomialE R q)) := by
  obtain ⟨s, hs, b, hb⟩ := gRingPolynomial_decomp R q e
  have hbQ : b ⊗ₜ[R] (1 : gRingPolynomialC R q) ∈ gRingPolynomialQ R q A := by
    have h1 := gRingPolynomial_map_le_Q R q A (gRingPolynomial_base_le R q hb)
    have h2 : algebraMap R (gRingPolynomialE R q) s * e ∈ gRingPolynomialQ R q A :=
      Ideal.mul_mem_left _ _ he
    have := (gRingPolynomialQ R q A).sub_mem h2 h1
    simpa using this
  rw [← gRingPolynomial_algebraMap_B_E, ← Ideal.mem_comap, gRingPolynomialQ_comap] at hbQ
  refine ⟨s, hs, ?_⟩
  have := (q.map (algebraMap B (gRingPolynomialE R q))).add_mem (gRingPolynomial_base_le R q hb)
    (Ideal.mem_map_of_mem (algebraMap B (gRingPolynomialE R q)) hbQ)
  rw [gRingPolynomial_algebraMap_B_E] at this
  simpa using this

def gRingPolynomialG : A →+* gRingPolynomialA2 R q A :=
  IsLocalization.lift (M := q.primeCompl)
    (g := (algebraMap (gRingPolynomialE R q) (gRingPolynomialA2 R q A)).comp
      (algebraMap B (gRingPolynomialE R q))) fun b => by
    refine IsLocalization.map_units (gRingPolynomialA2 R q A)
      (⟨algebraMap B (gRingPolynomialE R q) b, ?_⟩ : (gRingPolynomialQ R q A).primeCompl)
    intro h
    have : (b : B) ∈ (gRingPolynomialQ R q A).comap (algebraMap B (gRingPolynomialE R q)) := h
    rw [gRingPolynomialQ_comap] at this
    exact b.2 this

theorem gRingPolynomialG_algebraMap (b : B) :
    gRingPolynomialG R q A (algebraMap B A b) =
      algebraMap (gRingPolynomialE R q) (gRingPolynomialA2 R q A)
        (algebraMap B (gRingPolynomialE R q) b) := by
  rw [gRingPolynomialG, IsLocalization.lift_eq, RingHom.comp_apply]

theorem gRingPolynomialG_map_maximalIdeal :
    (maximalIdeal A).map (gRingPolynomialG R q A) = maximalIdeal (gRingPolynomialA2 R q A) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q A, Ideal.map_map,
    ← Localization.AtPrime.map_eq_maximalIdeal (I := gRingPolynomialQ R q A)]
  have hc : (gRingPolynomialG R q A).comp (algebraMap B A) =
      (algebraMap (gRingPolynomialE R q) (gRingPolynomialA2 R q A)).comp
        (algebraMap B (gRingPolynomialE R q)) :=
    RingHom.ext fun b => gRingPolynomialG_algebraMap R q A b
  rw [hc, ← Ideal.map_map]
  refine le_antisymm (Ideal.map_mono (gRingPolynomial_map_le_Q R q A)) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro e he
  obtain ⟨s, hs, hse⟩ := gRingPolynomialQ_smul_mem R q A he
  rw [Ideal.mem_comap]
  have hu : IsUnit (algebraMap (gRingPolynomialE R q) (gRingPolynomialA2 R q A)
      (algebraMap R (gRingPolynomialE R q) s)) :=
    IsLocalization.map_units (gRingPolynomialA2 R q A)
      (⟨_, gRingPolynomial_not_mem_Q R q A hs⟩ : (gRingPolynomialQ R q A).primeCompl)
  have h1 := Ideal.mem_map_of_mem (algebraMap (gRingPolynomialE R q) (gRingPolynomialA2 R q A)) hse
  rw [map_mul] at h1
  have h2 := Ideal.mul_mem_left _ (hu.unit⁻¹ : (gRingPolynomialA2 R q A)ˣ).1 h1
  rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h2

instance gRingPolynomialG_isLocalHom : IsLocalHom (gRingPolynomialG R q A) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal A := (mem_maximalIdeal a).2 hna
  have := Ideal.mem_map_of_mem (gRingPolynomialG R q A) hm
  rw [gRingPolynomialG_map_maximalIdeal] at this
  exact (mem_maximalIdeal _).1 this ha

theorem gRingPolynomialG_residue_surjective :
    Function.Surjective (ResidueField.map (gRingPolynomialG R q A)) := by
  set F := (ResidueField.map (gRingPolynomialG R q A)).fieldRange with hF
  have hB : ∀ b : B, residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _
      (algebraMap B (gRingPolynomialE R q) b)) ∈ F := by
    intro b
    rw [← gRingPolynomialG_algebraMap, ← ResidueField.map_residue]
    exact ⟨_, rfl⟩
  have hE : ∀ e : gRingPolynomialE R q,
      residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _ e) ∈ F := by
    intro e
    obtain ⟨s, hs, b, hb⟩ := gRingPolynomial_decomp R q e
    have hsQ := gRingPolynomial_not_mem_Q R q A hs
    have hdiff : algebraMap R (gRingPolynomialE R q) s * e - b ⊗ₜ[R] (1 : gRingPolynomialC R q) ∈
        gRingPolynomialQ R q A := gRingPolynomial_map_le_Q R q A (gRingPolynomial_base_le R q hb)
    have h1 : residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _
        (algebraMap R (gRingPolynomialE R q) s * e - b ⊗ₜ[R] (1 : gRingPolynomialC R q))) = 0 := by
      rw [residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal (I := gRingPolynomialQ R q A)]
      exact Ideal.mem_map_of_mem _ hdiff
    have hs0 : residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _
        (algebraMap R (gRingPolynomialE R q) s)) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal (I := gRingPolynomialQ R q A),
        IsLocalization.mem_map_algebraMap_iff (gRingPolynomialQ R q A).primeCompl]
      rintro ⟨⟨⟨z, hz⟩, ⟨t, ht⟩⟩, hzt⟩
      simp only at hzt
      rw [← map_mul, IsLocalization.eq_iff_exists (gRingPolynomialQ R q A).primeCompl] at hzt
      obtain ⟨c, hc⟩ := hzt
      have : (c : gRingPolynomialE R q) * (algebraMap R (gRingPolynomialE R q) s * t) ∈
          gRingPolynomialQ R q A := by
        rw [hc]; exact Ideal.mul_mem_left _ _ hz
      rcases (gRingPolynomialQ_isPrime R q A).mem_or_mem this with h | h
      · exact c.2 h
      rcases (gRingPolynomialQ_isPrime R q A).mem_or_mem h with h | h
      · exact hsQ h
      · exact ht h
    rw [RingHom.map_sub, RingHom.map_sub, sub_eq_zero, map_mul, map_mul, gRingPolynomial_algebraMap_R_E,
      ← gRingPolynomial_algebraMap_B_E] at h1
    rw [gRingPolynomial_algebraMap_R_E] at hs0
    have : residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _ e) =
        residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _
          (algebraMap B (gRingPolynomialE R q) b)) *
        (residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _
          (algebraMap B (gRingPolynomialE R q) (algebraMap R B s))))⁻¹ := by
      rw [← h1, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [this]
    exact F.mul_mem (hB b) (F.inv_mem (hB _))
  intro z
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨⟨e, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (gRingPolynomialQ R q A).primeCompl w
  have ht0 : residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _ t) ≠ 0 := by
    rw [Ne, residue_eq_zero_iff]
    intro h
    exact (mem_maximalIdeal _).1 h (IsLocalization.map_units (gRingPolynomialA2 R q A)
      (⟨t, ht⟩ : (gRingPolynomialQ R q A).primeCompl))
  have hw : residue (gRingPolynomialA2 R q A) (IsLocalization.mk' (gRingPolynomialA2 R q A) e
      (⟨t, ht⟩ : (gRingPolynomialQ R q A).primeCompl)) =
      residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _ e) *
        (residue (gRingPolynomialA2 R q A) (algebraMap (gRingPolynomialE R q) _ t))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ht0, ← map_mul, IsLocalization.mk'_spec]
  change ∃ a, _ = residue _ (IsLocalization.mk' (gRingPolynomialA2 R q A) e
      (⟨t, ht⟩ : (gRingPolynomialQ R q A).primeCompl))
  rw [hw]
  exact F.mul_mem (hE e) (F.inv_mem (hE t))

theorem gRingPolynomialG_residue_bijective :
    Function.Bijective (ResidueField.map (gRingPolynomialG R q A)) :=
  ⟨RingHom.injective _, gRingPolynomialG_residue_surjective R q A⟩

instance gRingPolynomialC_flat : Module.Flat R (gRingPolynomialC R q) := by
  have : Module.Flat R (gRingPolynomialO R q) :=
    IsLocalization.flat _ (gRingPolynomialBase R q).primeCompl
  exact Module.Flat.trans R (gRingPolynomialO R q) (gRingPolynomialC R q)

theorem gRingPolynomialG_flat : (gRingPolynomialG R q A).Flat := by
  let := (gRingPolynomialG R q A).toAlgebra
  have : IsScalarTower B A (gRingPolynomialA2 R q A) := IsScalarTower.of_algebraMap_eq fun b => by
    rw [RingHom.algebraMap_toAlgebra, gRingPolynomialG_algebraMap,
      IsScalarTower.algebraMap_apply B (gRingPolynomialE R q) (gRingPolynomialA2 R q A)]
  change Module.Flat A (gRingPolynomialA2 R q A)
  rw [Module.flat_iff_of_isLocalization A q.primeCompl]
  have : Module.Flat (gRingPolynomialE R q) (gRingPolynomialA2 R q A) :=
    IsLocalization.flat _ (gRingPolynomialQ R q A).primeCompl
  exact Module.Flat.trans B (gRingPolynomialE R q) (gRingPolynomialA2 R q A)
end Core

def GRingPolynomialGenericFibres (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    (x : Ideal R) [x.IsPrime], RingHom.ker (algebraMap R B) ≤ x →
    ∀ (y : Ideal (TensorProduct R B
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))))
      [y.IsPrime], y.comap (algebraMap B (TensorProduct R B
        (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)))) = ⊥ →
      IsRegularLocalRing (Localization.AtPrime y)

def GRingPolynomialCompletedFibres (R : Type u) [CommRing R] : Prop :=
  ∀ (x : Ideal R) [x.IsPrime] (E : Type u) [CommRing E]
    [Algebra (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) E]
    [Algebra.FiniteType
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) E]
    (Q : Ideal E) [Q.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    [Y.IsPrime],
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      (Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q)))).map (algebraMap E (Localization.AtPrime Y)))

section Core

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {B : Type u} [CommRing B] [Algebra R B]
  [Algebra.FiniteType R B] (q : Ideal B) [q.IsPrime] (A : Type u) [CommRing A] [Algebra B A]
  [IsLocalization.AtPrime A q] [IsLocalRing A]

theorem gRingPolynomialE_finiteType :
    letI : Algebra (gRingPolynomialC R q) (gRingPolynomialE R q) :=
      Algebra.TensorProduct.rightAlgebra
    Algebra.FiniteType (gRingPolynomialC R q) (gRingPolynomialE R q) := by
  let : Algebra (gRingPolynomialC R q) (gRingPolynomialE R q) :=
    Algebra.TensorProduct.rightAlgebra
  let f : TensorProduct R (gRingPolynomialC R q) B →ₐ[gRingPolynomialC R q] gRingPolynomialE R q :=
    { toRingHom := (Algebra.TensorProduct.comm R (gRingPolynomialC R q) B).toRingHom
      commutes' := fun c => by
        simp [Algebra.TensorProduct.algebraMap_apply, RingHom.algebraMap_toAlgebra] }
  exact Algebra.FiniteType.of_surjective f
    (Algebra.TensorProduct.comm R (gRingPolynomialC R q) B).surjective

instance gRingPolynomialE_isNoetherianRing : IsNoetherianRing (gRingPolynomialE R q) := by
  have : IsNoetherianRing (gRingPolynomialC R q) := completionFacts_isNoetherianRing _
  have : IsNoetherianRing (TensorProduct R (gRingPolynomialC R q) B) :=
    Algebra.FiniteType.isNoetherianRing (gRingPolynomialC R q) _
  exact isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R (gRingPolynomialC R q) B).toRingEquiv

instance gRingPolynomialA2_isNoetherianRing : IsNoetherianRing (gRingPolynomialA2 R q A) :=
  IsLocalization.isNoetherianRing (gRingPolynomialQ R q A).primeCompl _ inferInstance

include R q in
theorem gRingPolynomialA_isNoetherianRing : IsNoetherianRing A :=
  IsLocalization.isNoetherianRing q.primeCompl A (Algebra.FiniteType.isNoetherianRing R B)

theorem gRingPolynomial_exists_completion_equiv :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+*
        AdicCompletion (maximalIdeal (gRingPolynomialA2 R q A)) (gRingPolynomialA2 R q A),
      ∀ a : A, e (algebraMap A _ a) = algebraMap (gRingPolynomialA2 R q A) _
        (gRingPolynomialG R q A a) := by
  have := gRingPolynomialA_isNoetherianRing R q A
  let := (gRingPolynomialG R q A).toAlgebra
  have : IsLocalHom (algebraMap A (gRingPolynomialA2 R q A)) := gRingPolynomialG_isLocalHom R q A
  have : Module.Flat A (gRingPolynomialA2 R q A) := gRingPolynomialG_flat R q A
  exact gRingPolynomial_completion_equiv (gRingPolynomialG_map_maximalIdeal R q A)
    (gRingPolynomialG_residue_bijective R q A)

theorem gRingPolynomial_regular_of_fibres {E : Type*} [CommRing E] (Q : Ideal E) [Q.IsPrime]
    [IsNoetherianRing (Localization.AtPrime Q)]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    [Y.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))))))
    (hfib : IsRegularLocalRing (Localization.AtPrime Y ⧸ (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).map
        (algebraMap E (Localization.AtPrime Y)))) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  have hD : IsNoetherianRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)) :=
    completionFacts_isNoetherianRing _
  have hflat : (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))).Flat := by
    rw [IsScalarTower.algebraMap_eq E (Localization.AtPrime Q)]
    refine RingHom.Flat.comp ?_ ?_
    · rw [RingHom.flat_algebraMap_iff]
      exact IsLocalization.flat _ Q.primeCompl
    · rw [RingHom.flat_algebraMap_iff]
      infer_instance
  let φ := Localization.localRingHom (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))) Y
    (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) rfl
  let alg := φ.toAlgebra
  have hloc : IsLocalHom φ := Localization.isLocalHom_localRingHom _ _ _ _
  have hfl : @Module.Flat _ (Localization.AtPrime Y) _ _ alg.toModule :=
    RingHom.Flat.localRingHom hflat Y _ rfl
  have hYn : IsNoetherianRing (Localization.AtPrime Y) :=
    IsLocalization.isNoetherianRing Y.primeCompl _ hD
  have hc : φ.comp (algebraMap E (Localization.AtPrime (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))))) =
      algebraMap E (Localization.AtPrime Y) := RingHom.ext fun e => by
    rw [RingHom.comp_apply, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have hI : (maximalIdeal (Localization.AtPrime (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))))).map φ =
      (Y.comap (algebraMap E
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).map
        (algebraMap E (Localization.AtPrime Y)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))),
      Ideal.map_map, hc]
  have hq : IsRegularLocalRing (Localization.AtPrime Y ⧸ (maximalIdeal (Localization.AtPrime
      (Y.comap (algebraMap E
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))))).map φ) :=
    IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hI.symm)
  exact @regularityTools_of_flat _ (Localization.AtPrime Y) _ _ _ _ hYn alg hloc hfl hreg hq

include q in
theorem gRingPolynomial_regular_main [IsDomain B] (hgen : GRingPolynomialGenericFibres R)
    (hfib : GRingPolynomialCompletedFibres R) (y : Ideal (AdicCompletion (maximalIdeal A) A))
    [y.IsPrime] (hy : y.comap (algebraMap B (AdicCompletion (maximalIdeal A) A)) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have := gRingPolynomialA_isNoetherianRing R q A
  obtain ⟨eD, heD⟩ := gRingPolynomial_exists_completion_equiv R q A
  have hD2 : IsNoetherianRing
      (AdicCompletion (maximalIdeal (gRingPolynomialA2 R q A)) (gRingPolynomialA2 R q A)) :=
    completionFacts_isNoetherianRing _

  suffices h : ∀ (Y : Ideal (AdicCompletion (maximalIdeal (gRingPolynomialA2 R q A))
      (gRingPolynomialA2 R q A))) [Y.IsPrime], Y = Ideal.comap eD.symm y →
      IsRegularLocalRing (Localization.AtPrime Y) by
    have := h _ rfl
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (Ideal.comap eD.symm y))
      (Localization.AtPrime y) eD.symm (eD.symm.map_primeCompl_comap_eq y))
  intro Y _ hYdef
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Ideal (gRingPolynomialE R q), y₁ = Y.comap (algebraMap
    (gRingPolynomialE R q)
    (AdicCompletion (maximalIdeal (gRingPolynomialA2 R q A)) (gRingPolynomialA2 R q A))) := ⟨_, rfl⟩
  have : y₁.IsPrime := hy₁ ▸ inferInstance

  have hB : ∀ b : B, eD.symm (algebraMap (gRingPolynomialE R q)
      (AdicCompletion (maximalIdeal (gRingPolynomialA2 R q A)) (gRingPolynomialA2 R q A))
        (algebraMap B (gRingPolynomialE R q) b)) =
      algebraMap B (AdicCompletion (maximalIdeal A) A) b := by
    intro b
    rw [RingEquiv.symm_apply_eq, IsScalarTower.algebraMap_apply B A (AdicCompletion (maximalIdeal A) A),
      heD, gRingPolynomialG_algebraMap,
      ← IsScalarTower.algebraMap_apply (gRingPolynomialE R q) (gRingPolynomialA2 R q A)]
  have hy₁B : y₁.comap (algebraMap B (gRingPolynomialE R q)) = ⊥ := by
    rw [← hy]
    ext b
    simp only [hy₁, hYdef, Ideal.mem_comap]
    rw [hB]
  have hx : RingHom.ker (algebraMap R B) ≤ gRingPolynomialBase R q := by
    intro r hr
    rw [RingHom.mem_ker] at hr
    change algebraMap R B r ∈ q
    rw [hr]
    exact q.zero_mem
  have hreg₁ : IsRegularLocalRing (Localization.AtPrime y₁) :=
    hgen B (gRingPolynomialBase R q) hx y₁ hy₁B

  have hfibY : IsRegularLocalRing (Localization.AtPrime Y ⧸
      y₁.map (algebraMap (gRingPolynomialE R q) (Localization.AtPrime Y))) := by
    let : Algebra (gRingPolynomialC R q) (gRingPolynomialE R q) :=
      Algebra.TensorProduct.rightAlgebra
    have := gRingPolynomialE_finiteType R q
    rw [hy₁]
    exact hfib (gRingPolynomialBase R q) (gRingPolynomialE R q) (gRingPolynomialQ R q A) Y
  subst hy₁
  exact gRingPolynomial_regular_of_fibres (gRingPolynomialQ R q A) Y hreg₁ hfibY
end Core

theorem gRingPolynomialCore_regular {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hgen : GRingPolynomialGenericFibres R) (hfib : GRingPolynomialCompletedFibres R)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    (q : Ideal B) [q.IsPrime] (Aq : Type u) [CommRing Aq] [IsLocalRing Aq] [Algebra B Aq]
    [IsLocalization.AtPrime Aq q] (y : Ideal (AdicCompletion (maximalIdeal Aq) Aq)) [y.IsPrime]
    (hy : y.comap (algebraMap B (AdicCompletion (maximalIdeal Aq) Aq)) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) :=
  gRingPolynomial_regular_main R q Aq hgen hfib y hy

theorem gRingPolynomialCore_isGRing {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hgen : GRingPolynomialGenericFibres R) (hfib : GRingPolynomialCompletedFibres R)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] : IsGRing A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  refine gRingPolynomialReduction_isGRing fun B _ _ _ _ q _ Aq _ _ _ _ y _ hy => ?_
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  exact gRingPolynomialCore_regular hgen hfib B q Aq y hy

end Excellent

end LargeCharacteristic

end
