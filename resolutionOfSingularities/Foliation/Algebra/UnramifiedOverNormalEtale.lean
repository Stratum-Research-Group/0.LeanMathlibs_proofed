import Foliation.Algebra.UnramifiedOverNormalEtaleStatement

universe u

namespace Foliation.Algebra

open Polynomial IsLocalRing

section

theorem exists_isUnit_mul_eq_zero_of_standardEtale_domain {P A : Type*} [CommRing P] [CommRing A] [Algebra P A] [IsDomain P]
    [IsIntegrallyClosed P] [IsDomain A] (hinj : Function.Injective (algebraMap P A))
    (Pr : StandardEtalePair P) (ψ : Pr.Ring →ₐ[P] A) :
    ∃ t : Pr.Ring, IsUnit (ψ t) ∧ ∀ x, ψ x = 0 → t * x = 0 := by
  have : Module.IsTorsionFree P A := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hmap : Pr.HasMap (ψ Pr.X) := StandardEtalePair.hasMap_X.map ψ
  have hint : IsIntegral P (ψ Pr.X) := ⟨Pr.f, Pr.monic_f, by rw [← aeval_def]; exact hmap.1⟩
  obtain ⟨k, hk⟩ := minpoly.isIntegrallyClosed_dvd hint hmap.1
  have hh : aeval (ψ Pr.X) (minpoly P (ψ Pr.X)) = 0 := minpoly.aeval P _
  have hku : IsUnit (aeval (ψ Pr.X) k) := by
    have hder := hmap.isUnit_derivative_f
    rw [hk, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, hh, zero_mul, add_zero] at hder
    exact isUnit_of_mul_isUnit_right hder
  refine ⟨aeval Pr.X k, by rw [← aeval_algHom_apply]; exact hku, fun x hx => ?_⟩
  let pres : StandardEtalePresentation P Pr.Ring :=
    ⟨Pr, Pr.X, StandardEtalePair.hasMap_X, by
      simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  obtain ⟨p, n, hp⟩ := pres.exists_mul_aeval_x_g_pow_eq_aeval_x x
  have hp' : x * aeval Pr.X Pr.g ^ n = aeval Pr.X p := hp
  have hpa : aeval (ψ Pr.X) p = 0 := by
    have := congrArg ψ hp'
    rw [_root_.map_mul, hx, zero_mul, ← aeval_algHom_apply] at this
    exact this.symm
  obtain ⟨s, hs⟩ := minpoly.isIntegrallyClosed_dvd hint hpa
  have hfX : aeval Pr.X Pr.f = 0 := StandardEtalePair.hasMap_X.1
  have hgu : IsUnit (aeval Pr.X Pr.g ^ n) := StandardEtalePair.hasMap_X.2.pow n
  have h0 : aeval Pr.X k * x * aeval Pr.X Pr.g ^ n = 0 := by
    rw [mul_assoc, hp', hs, _root_.map_mul, ← mul_assoc, mul_comm (aeval Pr.X k), ← _root_.map_mul, ← hk, hfX,
      zero_mul]
  exact (hgu.mul_left_eq_zero).1 h0

end

theorem unramifiedOverNormalIsEssentiallyEtale : UnramifiedOverNormalIsEssentiallyEtale := by
  intro P A _ _ _ _ _ _ _ _ _ hinj _ hEFT hFU
  let S := Algebra.EssFiniteType.subalgebra P A
  let q : Ideal S := (maximalIdeal A).comap (algebraMap S A)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hunit : ∀ s : S, s ∉ q → IsUnit (algebraMap S A s) := fun s hs => by
    simpa [q, mem_maximalIdeal, mem_nonunits_iff] using hs
  have hM : Algebra.EssFiniteType.submonoid P A = q.primeCompl := by
    ext x
    simp [Algebra.EssFiniteType.submonoid, q, Ideal.primeCompl, IsUnit.mem_submonoid_iff,
      mem_maximalIdeal, mem_nonunits_iff]
  have hloc : IsLocalization q.primeCompl A :=
    hM ▸ Algebra.EssFiniteType.isLocalization (R := P) (S := A)
  have : Algebra.IsUnramifiedAt P q := Algebra.FormallyUnramified.of_equiv
    ((IsLocalization.algEquiv q.primeCompl A (Localization.AtPrime q)).restrictScalars P)
  obtain ⟨fS, hfS, Pr, φ, hφ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := P) q
  let ι : Localization.Away fS →ₐ[P] A :=
    IsLocalization.liftAlgHom (M := Submonoid.powers fS) (f := IsScalarTower.toAlgHom P S A)
      (by rintro ⟨_, n, rfl⟩; simpa using (hunit fS hfS).pow n)
  let ψ : Pr.Ring →ₐ[P] A := ι.comp φ
  have hψS : ∀ s : S, ∃ b, ψ b = algebraMap S A s := fun s => by
    obtain ⟨b, hb⟩ := hφ (algebraMap S (Localization.Away fS) s)
    refine ⟨b, ?_⟩
    simp only [ψ, AlgHom.comp_apply, hb, ι, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  obtain ⟨t, ht, hker⟩ := exists_isUnit_mul_eq_zero_of_standardEtale_domain hinj Pr ψ
  let Q : Ideal Pr.Ring := (maximalIdeal A).comap ψ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let : Algebra Pr.Ring A := ψ.toRingHom.toAlgebra
  have : IsScalarTower P Pr.Ring A := IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  have hQ : ∀ b : Pr.Ring, b ∉ Q ↔ IsUnit (ψ b) := fun b => by
    simp [Q, mem_maximalIdeal, mem_nonunits_iff]
  have hAQ : IsLocalization Q.primeCompl A := by
    rw [isLocalization_iff]
    refine ⟨fun y => (hQ y).1 y.2, fun z => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨⟨s1, s2⟩, e⟩ := IsLocalization.surj q.primeCompl z
      obtain ⟨b1, hb1⟩ := hψS s1
      obtain ⟨b2, hb2⟩ := hψS s2
      have hb2Q : b2 ∈ Q.primeCompl := (hQ b2).2 (hb2 ▸ hunit _ s2.2)
      exact ⟨(b1, ⟨b2, hb2Q⟩), by
        change z * ψ b2 = ψ b1
        rw [hb1, hb2]; exact e⟩
    · have hx : ψ (x - y) = 0 := by
        rw [_root_.map_sub, sub_eq_zero]; exact hxy
      refine ⟨⟨t, (hQ t).2 ht⟩, ?_⟩
      have := hker _ hx
      rw [mul_sub, sub_eq_zero] at this
      exact this
  exact ⟨Pr.Ring, inferInstance, inferInstance, inferInstance, Q, inferInstance,
    ⟨(IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) A).restrictScalars P⟩⟩

end Foliation.Algebra
