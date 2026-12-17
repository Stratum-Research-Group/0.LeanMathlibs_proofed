import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LaurentCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegralBirationalExtension
open Polynomial LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_injective {B L : Type u} [CommRing B] [CommRing L] (α : B →+* L) (hα : Function.Injective α) :
    Function.Injective (AddMonoidAlgebra.mapRingHom ℤ α) := by
  intro x y hxy
  ext l
  have := congrArg (fun z : LaurentPolynomial L => z.coeff l) hxy
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
  exact hα this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_range_mapRingHom {B L : Type u} [CommRing B] [CommRing L] (α : B →+* L) (hα : Function.Injective α)
    (x : LaurentPolynomial L) (hx : ∀ l, x.coeff l ∈ α.range) :
    x ∈ (AddMonoidAlgebra.mapRingHom ℤ α).range := by
  classical
  let c : L → B := fun y => if h : y ∈ α.range then h.choose else 0
  have hc : ∀ y ∈ α.range, α (c y) = y := fun y hy => by simp only [c, dif_pos hy]; exact hy.choose_spec
  have hc0 : c 0 = 0 := hα (by rw [hc 0 (zero_mem _), map_zero])
  refine ⟨AddMonoidAlgebra.ofCoeff (x.coeff.mapRange c hc0), ?_⟩
  ext l
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  show α ((x.coeff.mapRange c hc0) l) = x.coeff l
  rw [Finsupp.mapRange_apply, hc _ (hx l)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_comp_apply {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : LaurentPolynomial A) :
    AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.mapRingHom ℤ g x) =
      AddMonoidAlgebra.mapRingHom ℤ (f.comp g) x := by
  ext l; simp [AddMonoidAlgebra.coeff_mapRingHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_extends_of_integral_birational {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hint : φ.IsIntegral) (τ : A)
    (hτ : φ τ ∈ nonZeroDivisors B) (hbir : ∀ b, ∃ (n : ℕ) (a : A), φ τ ^ n * b = φ a)
    (hnorm : ∀ x : Localization.Away (φ τ), IsIntegral B x →
      x ∈ (algebraMap B (Localization.Away (φ τ))).range)
    (ρA : A →+* LaurentPolynomial A) (hτρ : ρA τ = AddMonoidAlgebra.single 1 τ)
    (hker : ∀ a, φ a = 0 → ∀ l, φ ((ρA a).coeff l) = 0) :
    ∃ ρB : B →+* LaurentPolynomial B, ρB.comp φ = (AddMonoidAlgebra.mapRingHom ℤ φ).comp ρA := by
  classical
  let L := Localization.Away (φ τ)
  let αB : B →+* L := algebraMap B L
  have hαB : Function.Injective αB :=
    IsLocalization.injective L (Submonoid.powers_le.mpr hτ)
  let K := RingHom.ker φ
  let mk : A →+* A ⧸ K := Ideal.Quotient.mk K
  let φ0 : A ⧸ K →+* B := RingHom.kerLift φ
  have hφ0 : Function.Injective φ0 := RingHom.kerLift_injective φ
  have hφ0mk : ∀ a, φ0 (mk a) = φ a := fun a => RingHom.kerLift_mk φ a
  let ρ0 : A ⧸ K →+* LaurentPolynomial (A ⧸ K) :=
    Ideal.Quotient.lift K ((AddMonoidAlgebra.mapRingHom ℤ mk).comp ρA) (by
      intro a ha
      ext l
      simp only [RingHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.coeff_mapRingHom,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hker a ha l)
  have hρ0 : ∀ a, ρ0 (mk a) = AddMonoidAlgebra.mapRingHom ℤ mk (ρA a) := fun a => Ideal.Quotient.lift_mk _ _ _
  let L0 := Localization.Away (mk τ)
  let g : A ⧸ K →+* LaurentPolynomial L0 := (AddMonoidAlgebra.mapRingHom ℤ (algebraMap (A ⧸ K) L0)).comp ρ0
  have hg : IsUnit (g (mk τ)) := by
    simp only [g, RingHom.coe_comp, Function.comp_apply, hρ0, hτρ, AddMonoidAlgebra.mapRingHom_single]
    rw [LaurentPolynomial.single_eq_C_mul_T]
    exact ((IsLocalization.Away.algebraMap_isUnit (mk τ)).map LaurentPolynomial.C).mul (LaurentPolynomial.isUnit_T 1)
  let ρL0 : L0 →+* LaurentPolynomial L0 := IsLocalization.Away.lift (mk τ) hg
  have hψu : IsUnit ((αB.comp φ0) (mk τ)) := by
    simp only [RingHom.coe_comp, Function.comp_apply, hφ0mk]
    exact IsLocalization.Away.algebraMap_isUnit (φ τ)
  let ψ : L0 →+* L := IsLocalization.Away.lift (mk τ) hψu
  have hψ : ∀ z, ψ (algebraMap (A ⧸ K) L0 z) = αB (φ0 z) := fun z => IsLocalization.lift_eq _ _
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨z, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (mk τ)) x
    have h1 := congrArg ψ (IsLocalization.mk'_spec L0 z (⟨mk τ ^ n, n, rfl⟩ : Submonoid.powers (mk τ)))
    simp only at hx h1
    rw [map_mul, hx, zero_mul, hψ] at h1
    have h2 : φ0 z = 0 := hαB (by rw [← h1, map_zero])
    have h3 : z = 0 := hφ0 (by rw [h2, map_zero])
    simp only [h3, IsLocalization.mk'_zero]
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ τ)) y
    obtain ⟨m, a, ha⟩ := hbir b
    refine ⟨IsLocalization.mk' L0 (mk a) (⟨mk τ ^ (m + n), m + n, rfl⟩ : Submonoid.powers (mk τ)), ?_⟩
    simp only
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have h1 := congrArg ψ (IsLocalization.mk'_spec L0 (mk a)
      (⟨mk τ ^ (m + n), m + n, rfl⟩ : Submonoid.powers (mk τ)))
    simp only at h1
    rw [map_mul, hψ, hψ, map_pow, hφ0mk, hφ0mk] at h1
    have hu : IsUnit (αB (φ τ) ^ m) := (IsLocalization.Away.algebraMap_isUnit (φ τ)).pow m
    apply hu.mul_left_cancel
    rw [← ha] at h1
    simp only [map_pow, map_mul] at h1 ⊢
    linear_combination h1
  let e : L0 ≃+* L := RingEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩
  let ρL : L →+* LaurentPolynomial L := (AddMonoidAlgebra.mapRingHom ℤ ψ).comp (ρL0.comp e.symm.toRingHom)
  have hcomp : ψ.comp ((algebraMap (A ⧸ K) L0).comp mk) = αB.comp φ :=
    RingHom.ext fun a' => by simp only [RingHom.coe_comp, Function.comp_apply, hψ, hφ0mk]
  have hkey : ∀ a, ρL (αB (φ a)) = AddMonoidAlgebra.mapRingHom ℤ (αB.comp φ) (ρA a) := by
    intro a
    have he : e.symm (αB (φ a)) = algebraMap (A ⧸ K) L0 (mk a) := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      show αB (φ a) = ψ _
      rw [hψ, hφ0mk]
    show AddMonoidAlgebra.mapRingHom ℤ ψ (ρL0 (e.symm (αB (φ a)))) = _
    rw [he, show ρL0 (algebraMap (A ⧸ K) L0 (mk a)) = g (mk a) from IsLocalization.lift_eq _ _]
    simp only [g, RingHom.coe_comp, Function.comp_apply, hρ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_comp_apply]
    rw [hcomp]
  have hcoeff : ∀ b l, (ρL (αB b)).coeff l ∈ αB.range := by
    intro b l
    obtain ⟨p, hpm, hp⟩ := hint b
    have hx : (AddMonoidAlgebra.mapRingHom ℤ (αB.comp φ)).IsIntegralElem (ρL (αB b)) := by
      refine ⟨p.map ρA, hpm.map ρA, ?_⟩
      rw [Polynomial.eval₂_map]
      have hfun : (AddMonoidAlgebra.mapRingHom ℤ (αB.comp φ)).comp ρA = (ρL.comp αB).comp φ :=
        RingHom.ext fun a => (hkey a).symm
      rw [hfun]
      calc _ = (ρL.comp αB) (p.eval₂ φ b) := (Polynomial.hom_eval₂ p φ (ρL.comp αB) b).symm
        _ = 0 := by rw [hp, map_zero]
    obtain ⟨q, hqm, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_isIntegralElem (αB.comp φ) _ hx l
    apply hnorm
    refine ⟨q.map φ, hqm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq
  have hmem : ∀ b, (ρL.comp αB) b ∈ (AddMonoidAlgebra.mapRingHom ℤ αB).range :=
    fun b => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_range_mapRingHom αB hαB _ (hcoeff b)
  let R' := (AddMonoidAlgebra.mapRingHom ℤ αB).range
  let e2 : LaurentPolynomial B ≃+* R' := RingEquiv.ofBijective (AddMonoidAlgebra.mapRingHom ℤ αB).rangeRestrict
    ⟨fun x y h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_injective αB hαB (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let ρB : B →+* LaurentPolynomial B := e2.symm.toRingHom.comp ((ρL.comp αB).codRestrict R' hmem)
  have hρB : ∀ b, AddMonoidAlgebra.mapRingHom ℤ αB (ρB b) = ρL (αB b) := by
    intro b
    have : e2 (ρB b) = (ρL.comp αB).codRestrict R' hmem b := RingEquiv.apply_symm_apply _ _
    exact congrArg Subtype.val this
  refine ⟨ρB, RingHom.ext fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_injective αB hαB ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [hρB, hkey, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mapRingHom_comp_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegralBirationalExtension
