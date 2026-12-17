import Foliation.CodimOne.Local.DerivationExponentialFlowOnCompletion
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale

universe u

open IsLocalRing MvPowerSeries

namespace Foliation.CodimOne.Local

theorem isRegularLocalRing_of_isHenselizationAtOrigin {κ : Type u} [Field κ] [CharZero κ] {R : Type u} [CommRing R] [Algebra κ R]
    {V : Type} [Fintype V] (y : V → R) (hH : Statement.IsHenselizationAtOrigin κ R y) : IsRegularLocalRing R := by
  classical
  obtain ⟨hHL, hy, hspan, hUP⟩ := hH
  let A := MvPolynomial V κ
  let p : Ideal A := RingHom.ker (MvPolynomial.constantCoeff : A →+* κ)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  let P := Localization.AtPrime p
  have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsIntegrallyClosed P :=
    isIntegrallyClosed_of_isLocalization P p.primeCompl p.primeCompl_le_nonZeroDivisors
  obtain ⟨H, iH, aH, hHens, -, -, -, hInd⟩ := Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds κ P
  obtain ⟨hHH, hPH, hUPH⟩ := hHens
  have := hHH
  have := hPH
  let _ : Algebra κ H := ((algebraMap P H).comp (algebraMap κ P)).toAlgebra
  have hκH : ∀ c : κ, algebraMap κ H c = algebraMap P H (algebraMap κ P c) := fun _ => rfl
  have hκP : ∀ c : κ, algebraMap κ P c = algebraMap A P (MvPolynomial.C c) := by
    intro c; rw [IsScalarTower.algebraMap_apply κ A P c, MvPolynomial.algebraMap_eq]

  let b : V → H := fun v => algebraMap P H (algebraMap A P (MvPolynomial.X v))
  have hXp : ∀ v, (MvPolynomial.X v : A) ∈ p := fun v => by
    show MvPolynomial.constantCoeff (MvPolynomial.X v : A) = 0
    exact MvPolynomial.constantCoeff_X κ v
  have hb : ∀ v, b v ∈ maximalIdeal H := fun v =>
    map_nonunit (algebraMap P H) _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff P p _).mpr (hXp v))
  obtain ⟨α, hα, -⟩ := hUP H b hb

  let g : A →ₐ[κ] R := MvPolynomial.aeval y
  have hgm : ∀ a ∈ p, g a ∈ maximalIdeal R := by
    intro a ha
    have := aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero (κ := κ) hy 1 a (fun d hd => by
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      subst hd0
      rw [← MvPolynomial.constantCoeff_eq]; exact ha)
    rwa [pow_one] at this
  have hunit : ∀ s : p.primeCompl, IsUnit (g.toRingHom (s : A)) := by
    intro s
    have hs : MvPolynomial.constantCoeff (s : A) ≠ 0 := s.2
    by_contra hnu
    have h1 : g (s : A) ∈ maximalIdeal R := hnu
    have h2 : g ((s : A) - MvPolynomial.C (MvPolynomial.constantCoeff (s : A))) ∈ maximalIdeal R := by
      apply hgm
      show MvPolynomial.constantCoeff _ = 0
      rw [map_sub, MvPolynomial.constantCoeff_C, sub_self]
    rw [map_sub, MvPolynomial.aeval_C] at h2
    have h3 : algebraMap κ R (MvPolynomial.constantCoeff (s : A)) ∈ maximalIdeal R := by
      have := sub_mem h1 h2
      rwa [sub_sub_cancel] at this
    exact h3 ((IsUnit.mk0 _ hs).map (algebraMap κ R))
  let f : P →+* R := IsLocalization.lift (M := p.primeCompl) (S := P) hunit
  have hf : ∀ a : A, f (algebraMap A P a) = g a := fun a => IsLocalization.lift_eq hunit a
  let _ : Algebra P R := f.toAlgebra
  have hfloc : IsLocalHom (algebraMap P R) := by
    constructor
    intro x hx
    by_contra hxu
    have hxm : x ∈ maximalIdeal P := hxu
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    replace hxm := (IsLocalization.AtPrime.mk'_mem_maximal_iff P p a s).mp hxm
    have hspec : g.toRingHom a = g.toRingHom (s : A) * f (IsLocalization.mk' P a s) :=
      (IsLocalization.lift_mk'_spec (M := p.primeCompl) (S := P) hunit a _ s).mp rfl
    have hu : IsUnit (g a) := by
      have h5 : IsUnit (g.toRingHom (s : A) * f (IsLocalization.mk' P a s)) := (hunit s).mul hx
      rw [← hspec] at h5; exact h5
    exact hgm a hxm hu
  have := hHL
  obtain ⟨β, hβ, -⟩ := hUPH R hfloc

  have hβκ : ∀ c : κ, β (algebraMap κ H c) = algebraMap κ R c := by
    intro c
    rw [hκH, β.commutes, hκP]
    show f (algebraMap A P (MvPolynomial.C c)) = _
    rw [hf, MvPolynomial.aeval_C]
  let β' : H →ₐ[κ] R := { β.toRingHom with commutes' := hβκ }

  have hβα : β'.comp α = AlgHom.id κ R := by
    have hv : ∀ v, (β'.comp α) (y v) = y v := by
      intro v
      show β (α (y v)) = y v
      rw [hα v, β.commutes]
      show f (algebraMap A P (MvPolynomial.X v)) = y v
      rw [hf, MvPolynomial.aeval_X]
    exact (hUP R y hy).unique hv (fun v => rfl)

  have hαm : ∀ z ∈ maximalIdeal R, α z ∈ maximalIdeal H := by
    have : maximalIdeal R ≤ Ideal.comap α (maximalIdeal H) := by
      rw [← hspan, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show α (y v) ∈ maximalIdeal H
      rw [hα v]; exact hb v
    exact fun z hz => this hz

  have hαf : (α.toRingHom.comp f) = algebraMap P H := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hf, MvPolynomial.aeval_C, ← hκP]
      show α (algebraMap κ R c) = algebraMap P H (algebraMap κ P c)
      rw [α.commutes]
      exact hκH c
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hf, MvPolynomial.aeval_X]
      show α (y v) = b v
      exact hα v
  let γ : H →ₐ[P] H :=
    { (α.toRingHom.comp β.toRingHom) with
      commutes' := fun x => by
        show α (β (algebraMap P H x)) = algebraMap P H x
        rw [β.commutes]
        exact congrArg (fun φ : P →+* H => φ x) hαf }
  have hγloc : IsLocalHom (γ : H →+* H) := by
    constructor
    intro x hx
    have h1 : IsUnit (β x) := by
      by_contra hnu
      exact hαm _ hnu hx
    exact hβ.map_nonunit x h1
  have hγ : γ = AlgHom.id P H := by
    obtain ⟨ψ, -, hψ⟩ := hUPH H hPH
    have e1 := hψ γ hγloc
    have e2 := hψ (AlgHom.id P H) (by
      constructor
      intro x hx
      exact hx)
    rw [e1, e2]
  have hinj : Function.Injective α := by
    intro z₁ z₂ h
    have := congrArg β' h
    have e1 : β' (α z₁) = z₁ := congrArg (fun φ : R →ₐ[κ] R => φ z₁) hβα
    have e2 : β' (α z₂) = z₂ := congrArg (fun φ : R →ₐ[κ] R => φ z₂) hβα
    rw [e1, e2] at this; exact this
  have hsurj : Function.Surjective α := by
    intro x
    refine ⟨β x, ?_⟩
    exact congrArg (fun φ : H →ₐ[P] H => φ x) hγ
  have hPreg : IsRegularLocalRing P := IsRegularRing.isRegularLocalRing_localization p
  have hHreg : IsRegularLocalRing H := (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular P H hInd).1
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective α.toRingHom ⟨hinj, hsurj⟩).symm

theorem isNoetherianRing_of_isHenselizationAtOrigin {κ : Type u} [Field κ] [CharZero κ] {R : Type u} [CommRing R] [Algebra κ R]
    {V : Type} [Fintype V] (y : V → R) (hH : Statement.IsHenselizationAtOrigin κ R y) : IsNoetherianRing R := by
  have := isRegularLocalRing_of_isHenselizationAtOrigin y hH
  infer_instance

theorem mem_maximalIdeal_pow_of_completionMap_mem_pow {κ : Type u} [Field κ] {R : Type u} [CommRing R] [Algebra κ R] [IsLocalRing R]
    {V : Type} [Fintype V] {y : V → R} (φ : R →ₐ[κ] κ) (hy : ∀ v, y v ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range y) = maximalIdeal R) (cmp : R →ₐ[κ] MvPowerSeries V κ)
    (hcmp : ∀ v, cmp (y v) = X v) (z : R) (n : ℕ) (hz : cmp z ∈ varsIdeal V κ ^ n) : z ∈ maximalIdeal R ^ n := by
  obtain ⟨q, hq⟩ := exists_polynomial_approximation_mod_maximalIdeal_pow φ hy hspan n z
  have hcw := maximalIdeal_pow_le_comap_completionMap cmp hcmp hspan n hq
  have e : cmp z - cmp (z - MvPolynomial.aeval y q) = (q : MvPowerSeries V κ) := by
    rw [map_sub, completionMap_aeval cmp hcmp, sub_sub_cancel]
  have hqm : MvPolynomial.aeval y q ∈ maximalIdeal R ^ n := by
    apply aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero hy n q
    intro d hd
    have h2 := (mem_varsIdeal_pow_iff n _).mp (sub_mem hz hcw) d hd
    rw [e, MvPolynomial.coeff_coe] at h2
    exact h2
  have : z = MvPolynomial.aeval y q + (z - MvPolynomial.aeval y q) := by ring
  rw [this]; exact add_mem hqm hq

theorem completionMap_injective_of_isHenselizationAtOrigin {κ : Type u} [Field κ] [CharZero κ] {R : Type u} [CommRing R] [Algebra κ R]
    {V : Type} [Fintype V] (y : V → R) (hH : Statement.IsHenselizationAtOrigin κ R y) (cmp : R →ₐ[κ] MvPowerSeries V κ)
    (hcmp : ∀ v, cmp (y v) = X v) : Function.Injective cmp := by
  have hreg := isRegularLocalRing_of_isHenselizationAtOrigin y hH
  obtain ⟨hHL, hy, hspan, hUP⟩ := hH
  obtain ⟨φ, -, -⟩ := hUP κ (fun _ => (0 : κ)) (fun _ => Ideal.zero_mem _)
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hmem : z ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
    rw [Ideal.mem_iInf]; intro n
    exact mem_maximalIdeal_pow_of_completionMap_mem_pow φ hy hspan cmp hcmp z n (by rw [hz]; exact zero_mem _)
  rw [hK, Ideal.mem_bot] at hmem
  exact hmem

end Foliation.CodimOne.Local
