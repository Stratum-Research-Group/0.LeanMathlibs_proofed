import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open IsLocalRing

section Core

theorem isDiscreteValuationRing_of_integrallyClosed_in_finite_ext (O K1 : Type*) {C L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K1] [Field L] [CommRing C] [IsDomain C] [IsLocalRing C]
    [Algebra O K1] [IsFractionRing O K1] [Algebra K1 L] [FiniteDimensional K1 L] [CharZero K1]
    [Algebra O L] [IsScalarTower O K1 L] [Algebra C L] [Algebra O C] [IsScalarTower O C L]
    (hinj : Function.Injective (algebraMap C L))
    (hic : ∀ x : L, IsIntegral C x → ∃ c : C, algebraMap C L c = x)
    (hne : ∃ x : L, ∀ c : C, algebraMap C L c ≠ x) : IsDiscreteValuationRing C := by
  classical
  haveI : Algebra.IsSeparable K1 L := Algebra.IsSeparable.of_integral K1 L
  haveI : IsDedekindDomain (integralClosure O L) := integralClosure.isDedekindDomain O K1 L
  haveI : IsFractionRing (integralClosure O L) L := integralClosure.isFractionRing_of_finite_extension K1 L
  have hOtC : ∀ x : integralClosure O L, ∃ c : C, algebraMap C L c = x := fun x =>
    hic x (IsIntegral.tower_top (R := O) x.2)
  let φ : integralClosure O L →+* C :=
    { toFun := fun x => (hOtC x).choose
      map_one' := hinj (by simp only [(hOtC 1).choose_spec, map_one, OneMemClass.coe_one])
      map_mul' := fun x y => hinj (by
        simp only [(hOtC (x * y)).choose_spec, map_mul, (hOtC x).choose_spec, (hOtC y).choose_spec,
          MulMemClass.coe_mul])
      map_zero' := hinj (by simp only [(hOtC 0).choose_spec, map_zero, ZeroMemClass.coe_zero])
      map_add' := fun x y => hinj (by
        simp only [(hOtC (x + y)).choose_spec, map_add, (hOtC x).choose_spec, (hOtC y).choose_spec,
          AddMemClass.coe_add]) }
  have hφ : ∀ x, algebraMap C L (φ x) = (x : L) := fun x => (hOtC x).choose_spec
  have hφinj : Function.Injective φ := fun x y h => Subtype.ext (by rw [← hφ x, ← hφ y, h])
  set M : Ideal (integralClosure O L) := Ideal.comap φ (maximalIdeal C) with hMdef
  haveI hMp : M.IsPrime := Ideal.IsPrime.comap φ
  have hnotM : ∀ x, x ∉ M → IsUnit (φ x) := by
    intro x hx
    by_contra h
    exact hx (Ideal.mem_comap.2 ((mem_maximalIdeal _).2 h))

  have hM0 : M ≠ ⊥ := by
    intro hM
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, d, hd, hxyd⟩ := IsFractionRing.div_surjective (A := integralClosure O L) x
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hdM : d ∉ M := by rw [hM, Ideal.mem_bot]; exact hd0
    obtain ⟨v, hv⟩ := hnotM d hdM
    apply hx (φ y * ↑v⁻¹)
    have hinv : algebraMap C L (↑v⁻¹ : C) = ((d : integralClosure O L) : L)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hφ d, ← hv, ← map_mul, Units.inv_mul, map_one]
    rw [← hxyd, map_mul, hinv, hφ, div_eq_mul_inv]
    rfl
  haveI hMmax : M.IsMaximal := Ideal.IsPrime.isMaximal hMp hM0

  haveI : IsDomain (Localization.AtPrime M) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors M)
  haveI hV : IsDiscreteValuationRing (Localization.AtPrime M) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure O L) hM0 _
  have hunits : ∀ s : M.primeCompl, IsUnit (φ s) := fun s => hnotM s (Ideal.mem_primeCompl_iff.1 s.2)
  set ψ : Localization.AtPrime M →+* C := IsLocalization.lift hunits with hψdef
  have hψa : ∀ x, ψ (algebraMap _ (Localization.AtPrime M) x) = φ x := fun x => IsLocalization.lift_eq hunits x
  have hψinj : Function.Injective ψ := by
    refine (IsLocalization.lift_injective_iff hunits).2 (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
    · have := congrArg ψ h
      rwa [hψa, hψa] at this
    · rw [hφinj h]
  have hloc_inj : Function.Injective (algebraMap (integralClosure O L) (Localization.AtPrime M)) :=
    IsLocalization.injective (Localization.AtPrime M) (Ideal.primeCompl_le_nonZeroDivisors M)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime M)
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  set P := ψ ϖ with hPdef
  have hP0 : P ≠ 0 := fun h => hϖ0 (hψinj (by rw [← hPdef, h, map_zero]))

  have hPnu : ¬ IsUnit P := by
    intro hPu
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.mk'_surjective M.primeCompl (S := Localization.AtPrime M) ϖ
    simp only at hms
    have hPe : P * φ s = φ m := by
      have := congrArg ψ (IsLocalization.mk'_spec (Localization.AtPrime M) m s)
      rw [map_mul, hψa, hψa, hms] at this
      exact this
    have hmu : IsUnit (φ m) := by
      rw [← hPe]; exact hPu.mul (hunits s)
    have hmM : m ∈ M.primeCompl := fun hm => ((mem_maximalIdeal _).1 (Ideal.mem_comap.1 hm)) hmu
    have : IsUnit ϖ := by
      rw [← hms]; exact (IsLocalization.AtPrime.isUnit_mk'_iff _ M m s).2 hmM
    exact hϖ.not_isUnit this

  have hψsurj : Function.Surjective ψ := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, by rw [hc, map_zero]⟩
    obtain ⟨y, d, hd, hxyd⟩ := IsFractionRing.div_surjective (A := integralClosure O L) (algebraMap C L c)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hdL : ((d : integralClosure O L) : L) ≠ 0 := fun h => hd0 (Subtype.ext h)
    have hrel : c * φ d = φ y := by
      apply hinj
      rw [map_mul, hφ, hφ, ← hxyd]
      show ((y : integralClosure O L) : L) / (d : L) * (d : L) = (y : L)
      field_simp
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hrel
      rcases mul_eq_zero.1 hrel with h | h
      · exact hc h
      · exact hd0 (hφinj (by rw [h, map_zero]))
    have hφd0 : φ d ≠ 0 := fun h => hd0 (hφinj (by rw [h, map_zero]))
    obtain ⟨a, uy, hay⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (x := algebraMap _ (Localization.AtPrime M) y) (fun h => hy0 (hloc_inj (by rw [h, map_zero]))) hϖ
    obtain ⟨b, ud, hbd⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (x := algebraMap _ (Localization.AtPrime M) d) (fun h => hd0 (hloc_inj (by rw [h, map_zero]))) hϖ
    have E1 : φ d * ψ ud = P ^ b := by rw [← hψa, ← map_mul, hbd, map_pow]
    have E2 : φ y * ψ uy = P ^ a := by rw [← hψa, ← map_mul, hay, map_pow]
    have E4 : ψ uy * ψ ↑uy⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rcases le_or_gt b a with hba | hab
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hba
      refine ⟨ϖ ^ n * ↑ud * ↑uy⁻¹, ?_⟩
      apply mul_right_cancel₀ hφd0
      rw [map_mul, map_mul, map_pow, ← hPdef]
      linear_combination (P ^ n * ψ ↑uy⁻¹) * E1 - ψ ↑uy⁻¹ * E2 + φ y * E4 - hrel
    · exfalso
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : P ^ a * (c * P ^ (n + 1) - ψ ↑uy⁻¹ * ψ ud) = 0 := by
        linear_combination (-c) * E1 + ψ ud * hrel + ψ ↑uy⁻¹ * ψ ud * E2 - φ y * ψ ud * E4
      have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hP0))
      have hu : IsUnit (c * P ^ (n + 1)) := by
        rw [h2]; exact ((Units.map (ψ : Localization.AtPrime M →* C) uy⁻¹).isUnit).mul
          ((Units.map (ψ : Localization.AtPrime M →* C) ud).isUnit)
      apply hPnu
      have : c * P ^ (n + 1) = P * (P ^ n * c) := by ring
      rw [this] at hu
      exact isUnit_of_mul_isUnit_left hu
  haveI : IsPrincipalIdealRing C := IsPrincipalIdealRing.of_surjective ψ hψsurj
  refine { not_a_field' := ?_ }
  intro hmax
  apply hM0
  rw [hMdef, hmax]
  exact Ideal.comap_bot_of_injective φ hφinj

end Core

end Foliation.AllRanks.Global.FieldCriterion
