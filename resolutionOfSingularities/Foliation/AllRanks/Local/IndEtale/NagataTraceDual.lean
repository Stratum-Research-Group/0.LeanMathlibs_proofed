import Mathlib

universe u

namespace Foliation.AllRanks.Local.IndEtale

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A R Ω K L : Type u} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Field Ω] [Field K] [Field L]
  [Algebra A R] [Algebra R Ω] [Algebra A Ω] [IsScalarTower A R Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω]
  [IsScalarTower A K Ω] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

theorem mem_range_of_isIntegral_of_mul_eq [IsIntegrallyClosed R] (hinj : Function.Injective (algebraMap R Ω)) {z : Ω} {α β : R}
    (hβ : β ≠ 0) (he : z * algebraMap R Ω β = algebraMap R Ω α) (hz : IsIntegral R z) :
    ∃ r : R, algebraMap R Ω r = z := by
  let j : FractionRing R →ₐ[R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId R Ω) hinj
  have hβ' : algebraMap R Ω β ≠ 0 := fun h => hβ (hinj (by rw [h, map_zero]))
  have hw : j (algebraMap R _ α / algebraMap R _ β) = z := by
    rw [map_div₀, j.commutes, j.commutes, ← he, mul_div_cancel_right₀ _ hβ']
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    ((isIntegral_algHom_iff j j.toRingHom.injective).1 (hw ▸ hz))
  exact ⟨r, by rw [← hw, ← hr, j.commutes]⟩

variable (ι : L →ₐ[K] Ω)

theorem embedding_algebraMap_comm (a : A) : ι (algebraMap A L a) = algebraMap R Ω (algebraMap A R a) := by
  rw [IsScalarTower.algebraMap_apply A K L, ι.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A R Ω]

theorem mem_range_of_isIntegral_over_base [IsIntegrallyClosed R] (hinj : Function.Injective (algebraMap R Ω))
    (hLR : ∀ y : L, ∃ α β : R, β ≠ 0 ∧ ι y * algebraMap R Ω β = algebraMap R Ω α) {y : L} (hy : IsIntegral A y) :
    ∃ r : R, algebraMap R Ω r = ι y := by
  obtain ⟨α, β, hβ, he⟩ := hLR y
  exact mem_range_of_isIntegral_of_mul_eq hinj hβ he (hy.map (ι.restrictScalars A)).tower_top

def localizationAtPrimeElement (Ω : Type u) [Field Ω] [Algebra R Ω] {q : R} (hq : Prime q) : Subring Ω where
  carrier := {z | ∃ α β : R, ¬ q ∣ β ∧ z * algebraMap R Ω β = algebraMap R Ω α}
  mul_mem' := by
    rintro x y ⟨a, b, hb, h1⟩ ⟨c, d, hd, h2⟩
    exact ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul, map_mul, ← h1, ← h2]; ring⟩
  one_mem' := ⟨1, 1, hq.not_dvd_one, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, h1⟩ ⟨c, d, hd, h2⟩
    exact ⟨a * d + c * b, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by
      rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]; ring⟩
  zero_mem' := ⟨0, 1, hq.not_dvd_one, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, h1⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← h1]; ring⟩

def primeElementPowIdeal (Ω : Type u) [Field Ω] [Algebra R Ω] {q : R} (hq : Prime q) (n : ℕ) : Ideal (localizationAtPrimeElement Ω hq) where
  carrier := {z | ∃ α β : R, ¬ q ∣ β ∧ q ^ n ∣ α ∧ (z : Ω) * algebraMap R Ω β = algebraMap R Ω α}
  add_mem' := by
    rintro x y ⟨a, b, hb, ha, h1⟩ ⟨c, d, hd, hc, h2⟩
    exact ⟨a * d + c * b, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd,
      dvd_add (ha.mul_right _) (hc.mul_right _), by
      rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← h1, ← h2]; ring⟩
  zero_mem' := ⟨0, 1, hq.not_dvd_one, dvd_zero _, by simp⟩
  smul_mem' := by
    rintro x y ⟨c, d, hd, hc, h2⟩
    obtain ⟨a, b, hb, h1⟩ := x.2
    exact ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, hc.mul_left _, by
      rw [smul_eq_mul, Subring.coe_mul, map_mul, map_mul, ← h1, ← h2]; ring⟩

theorem pow_dvd_of_mem_primeElementPowIdeal (hinj : Function.Injective (algebraMap R Ω)) {q : R} (hq : Prime q) {n : ℕ} {z : localizationAtPrimeElement Ω hq}
    (hz : z ∈ primeElementPowIdeal Ω hq n) {α β : R} (he : (z : Ω) * algebraMap R Ω β = algebraMap R Ω α) : q ^ n ∣ α := by
  obtain ⟨a, b, hb, ha, h1⟩ := hz
  have e : α * b = a * β := hinj (by rw [map_mul, map_mul, ← he, ← h1]; ring)
  exact hq.pow_dvd_of_dvd_mul_right n hb (e ▸ ha.mul_right β)

theorem primeElementPowIdeal_one_isPrime (hinj : Function.Injective (algebraMap R Ω)) {q : R} (hq : Prime q) : (primeElementPowIdeal Ω hq 1).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have := pow_dvd_of_mem_primeElementPowIdeal hinj hq ((Ideal.eq_top_iff_one _).1 h) (α := 1) (β := 1) (by simp)
    exact hq.not_dvd_one (by simpa using this)
  · obtain ⟨a, b, hb, h1⟩ := x.2
    obtain ⟨c, d, hd, h2⟩ := y.2
    have := pow_dvd_of_mem_primeElementPowIdeal hinj hq hxy (α := a * c) (β := b * d)
      (by rw [Subring.coe_mul, map_mul, map_mul, ← h1, ← h2]; ring)
    rw [pow_one] at this
    rcases hq.dvd_or_dvd this with h | h
    · exact Or.inl ⟨a, b, hb, by simpa using h, h1⟩
    · exact Or.inr ⟨c, d, hd, by simpa using h, h2⟩

theorem mul_mem_primeElementPowIdeal_two {q : R} (hq : Prime q) {x y : localizationAtPrimeElement Ω hq} (hx : x ∈ primeElementPowIdeal Ω hq 1) (hy : y ∈ primeElementPowIdeal Ω hq 1) :
    x * y ∈ primeElementPowIdeal Ω hq 2 := by
  obtain ⟨a, b, hb, ha, h1⟩ := hx
  obtain ⟨c, d, hd, hc, h2⟩ := hy
  exact ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add]; exact mul_dvd_mul ha hc, by
    rw [Subring.coe_mul, map_mul, map_mul, ← h1, ← h2]; ring⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem traceDual_mem_localizationAtPrimeElement [IsNoetherianRing A] [IsIntegrallyClosed A] [IsIntegrallyClosed R] [Algebra ℚ A]
    [FiniteDimensional K L] (hinj : Function.Injective (algebraMap R Ω))
    (hLR : ∀ y : L, ∃ α β : R, β ≠ 0 ∧ ι y * algebraMap R Ω β = algebraMap R Ω α)
    {q : R} (hq : Prime q) {π : A} (hπ : Prime π) (h1 : q ∣ algebraMap A R π)
    (h2 : ∀ a : A, q ∣ algebraMap A R a → π ∣ a) (h3 : ¬ q ^ 2 ∣ algebraMap A R π)
    {y : L} (hy : ∀ b : L, IsIntegral A b → ∃ a : A, algebraMap A K a = Algebra.trace K L (y * b)) :
    ι y ∈ localizationAtPrimeElement Ω hq := by
  haveI : CharZero A := algebraRat.charZero A
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  let p : Ideal A := Ideal.span {π}
  haveI hp : p.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  let Ap : Subalgebra A K := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  haveI : IsLocalization.AtPrime Ap p := Localization.subalgebra.isLocalization_ofField K _ _
  haveI : IsFractionRing Ap K := Localization.subalgebra.isFractionRing_ofField K _ _
  haveI : IsLocalRing Ap := IsLocalization.AtPrime.isLocalRing Ap p
  haveI : IsNoetherianRing Ap := IsLocalization.isNoetherianRing p.primeCompl Ap inferInstance
  have hmax : IsLocalRing.maximalIdeal Ap = Ideal.span {algebraMap A Ap π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Ap, Ideal.map_span, Set.image_singleton]
  haveI : IsDedekindDomain Ap := by
    have hpr : (IsLocalRing.maximalIdeal Ap).IsPrincipal := ⟨_, hmax⟩
    exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain Ap).out 5 3).1 hpr
  haveI : IsScalarTower A Ap L := IsScalarTower.of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply A K L a
  let B := integralClosure Ap L
  haveI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain Ap K L B
  haveI : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension Ap K L B
  have hAL : Function.Injective (algebraMap Ap L) := (algebraMap K L).injective.comp Subtype.val_injective
  haveI : FaithfulSMul Ap B := (faithfulSMul_iff_algebraMap_injective Ap B).2 fun a b h =>
    hAL (congrArg Subtype.val h)
  haveI : Module.Finite Ap B := IsIntegralClosure.finite Ap K L B
  have hden : ∀ b : B, ∃ s : A, ¬ π ∣ s ∧ IsIntegral A (algebraMap A L s * b) := by
    intro b
    obtain ⟨⟨s, hs⟩, hsb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl (b : L) b.2
    exact ⟨s, fun h => hs (Ideal.mem_span_singleton.2 h), by rwa [Submonoid.mk_smul, Algebra.smul_def] at hsb⟩
  have hBW : ∀ b : B, ι b ∈ localizationAtPrimeElement Ω hq := by
    intro b
    obtain ⟨s, hs, hsb⟩ := hden b
    obtain ⟨r, hr⟩ := mem_range_of_isIntegral_over_base ι hinj hLR hsb
    exact ⟨r, algebraMap A R s, fun h => hs (h2 s h), by rw [hr, map_mul, embedding_algebraMap_comm (R := R), mul_comm]⟩
  let ψ : B →+* localizationAtPrimeElement Ω hq := (ι.toRingHom.comp B.val.toRingHom).codRestrict _ hBW
  haveI := primeElementPowIdeal_one_isPrime hinj hq
  let P : Ideal B := (primeElementPowIdeal Ω hq 1).comap ψ
  haveI hPp : P.IsPrime := Ideal.comap_isPrime _ _
  let πB : B := algebraMap Ap B (algebraMap A Ap π)
  have hψπ : ((ψ πB : localizationAtPrimeElement Ω hq) : Ω) = algebraMap R Ω (algebraMap A R π) := by
    rw [← embedding_algebraMap_comm (R := R) ι]; exact congrArg ι (IsScalarTower.algebraMap_apply A Ap L π).symm
  have hπP : πB ∈ P := ⟨algebraMap A R π, 1, hq.not_dvd_one, by simpa using h1, by rw [hψπ]; simp⟩
  have hπ0 : πB ≠ 0 := by
    intro h
    have : algebraMap A Ap π = 0 := FaithfulSMul.algebraMap_injective Ap B (h.trans (map_zero _).symm)
    exact hπ.ne_zero (IsFractionRing.injective A K (by rw [map_zero]; exact congrArg Subtype.val this))
  haveI hPm : P.IsMaximal := hPp.isMaximal fun h => hπ0 (by rw [h] at hπP; exact hπP)
  haveI : P.LiesOver (IsLocalRing.maximalIdeal Ap) := ⟨by
    refine le_antisymm ?_ (IsLocalRing.le_maximalIdeal (Ideal.comap_isPrime _ P).ne_top)
    rw [hmax, Ideal.span_singleton_le_iff_mem]; exact hπP⟩
  obtain ⟨Q, hQ⟩ : P ∣ (IsLocalRing.maximalIdeal Ap).map (algebraMap Ap B) := by
    rw [Ideal.dvd_iff_le, hmax, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]; exact hπP
  have hcop : IsCoprime P Q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hQP : Q ≤ P := le_sup_right.trans (hPm.eq_of_le hne le_sup_left).ge
    have hmem : πB ∈ P * P := by
      refine Ideal.mul_mono_right hQP ?_
      rw [← hQ, hmax]; exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    have hle : P * P ≤ (primeElementPowIdeal Ω hq 2).comap ψ := Ideal.mul_le.2 fun a ha b hb => by
      rw [Ideal.mem_comap, map_mul]; exact mul_mem_primeElementPowIdeal_two hq ha hb
    exact h3 (pow_dvd_of_mem_primeElementPowIdeal hinj hq (hle hmem) (β := 1) (by rw [hψπ]; simp))
  haveI : CharZero Ap := inferInstance
  haveI : Algebra.IsSeparable (FractionRing Ap) (FractionRing B) := by
    haveI : CharZero (FractionRing Ap) := charZero_of_injective_algebraMap (IsFractionRing.injective Ap _)
    haveI : Algebra.IsAlgebraic (FractionRing Ap) (FractionRing B) := isAlgebraic_of_isFractionRing (R := Ap) (S := B) ..
    infer_instance
  haveI : Algebra.IsSeparable (Ap ⧸ IsLocalRing.maximalIdeal Ap) (B ⧸ P) := by
    letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal Ap)
    letI := Ideal.Quotient.field P
    haveI : CharZero (Ap ⧸ IsLocalRing.maximalIdeal Ap) :=
      charZero_of_injective_ringHom (((Ideal.Quotient.mk _).comp (algebraMap A Ap)).comp (algebraMap ℚ A)).injective
    haveI : Algebra.IsAlgebraic (Ap ⧸ IsLocalRing.maximalIdeal Ap) (B ⧸ P) := Algebra.IsIntegral.isAlgebraic
    infer_instance
  have hnd := not_dvd_differentIdeal_of_isCoprime_of_isSeparable Ap P Q hcop hQ.symm
  rw [Ideal.dvd_iff_le] at hnd
  obtain ⟨δ, hδ, hδP⟩ := SetLike.not_le_iff_exists.1 hnd
  have hyd : y ∈ Submodule.traceDual Ap K (1 : Submodule B L) := by
    rw [Submodule.mem_traceDual]
    rintro _ ⟨b, rfl⟩
    obtain ⟨s, hs, hsb⟩ := hden b
    obtain ⟨a, ha⟩ := hy _ hsb
    have hsu : IsUnit (algebraMap A Ap s) :=
      IsLocalization.map_units Ap (⟨s, fun h => hs (Ideal.mem_span_singleton.1 h)⟩ : p.primeCompl)
    obtain ⟨v, hv⟩ := hsu.exists_left_inv
    refine ⟨v * algebraMap A Ap a, ?_⟩
    have hv' : (v : K) * algebraMap A K s = 1 := congrArg Subtype.val hv
    have e : y * (algebraMap A L s * b) = algebraMap A K s • (y * b) := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]; ring
    rw [e, map_smul, smul_eq_mul] at ha
    show (v : K) * algebraMap A K a = Algebra.traceForm K L y _
    rw [ha, ← mul_assoc, hv', one_mul, Algebra.traceForm_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one]
    rfl
  have hδ' : (δ : L) ∈ IsLocalization.coeSubmodule L (differentIdeal Ap B) := ⟨δ, hδ, rfl⟩
  rw [coeSubmodule_differentIdeal Ap K, Submodule.mem_div_iff_forall_mul_mem] at hδ'
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hδ' y hyd)
  obtain ⟨a1, b1, hb1, e1⟩ := hBW b
  obtain ⟨a2, b2, hb2, e2⟩ := hBW δ
  refine ⟨a1 * b2, a2 * b1, fun h => (hq.dvd_or_dvd h).elim (fun h' => hδP ⟨a2, b2, hb2, by simpa using h', e2⟩) hb1, ?_⟩
  have e3 : ι b = ι δ * ι y := by rw [← map_mul, ← hb]; rfl
  rw [map_mul, map_mul, ← e1, ← e2, e3]; ring

theorem traceDual_mem_range [IsNoetherianRing A] [IsIntegrallyClosed A] [UniqueFactorizationMonoid R] [Algebra ℚ A]
    [FiniteDimensional K L] (hinj : Function.Injective (algebraMap R Ω))
    (hLR : ∀ y : L, ∃ α β : R, β ≠ 0 ∧ ι y * algebraMap R Ω β = algebraMap R Ω α)
    (hsq : ∀ q : R, Prime q → (∀ a : A, q ∣ algebraMap A R a → a = 0) ∨ ∃ π : A, Prime π ∧ q ∣ algebraMap A R π ∧
      (∀ a : A, q ∣ algebraMap A R a → π ∣ a) ∧ ¬ q ^ 2 ∣ algebraMap A R π)
    {y : L} (hy : ∀ b : L, IsIntegral A b → ∃ a : A, algebraMap A K a = Algebra.trace K L (y * b)) :
    ∃ r : R, algebraMap R Ω r = ι y := by
  have hW : ∀ (q : R) (hq : Prime q), ι y ∈ localizationAtPrimeElement Ω hq := by
    intro q hq
    rcases hsq q hq with h | ⟨π, hπ, h1, h2, h3⟩
    · have halg : IsAlgebraic A y := (IsFractionRing.isAlgebraic_iff A K L).2 (Algebra.IsAlgebraic.isAlgebraic y)
      obtain ⟨a, ha0, ha⟩ := halg.exists_integral_multiple
      obtain ⟨r, hr⟩ := mem_range_of_isIntegral_over_base ι hinj hLR ha
      exact ⟨r, algebraMap A R a, fun hd => ha0 (h a hd), by
        rw [hr, Algebra.smul_def, map_mul, embedding_algebraMap_comm (R := R), mul_comm]⟩
    · exact traceDual_mem_localizationAtPrimeElement ι hinj hLR hq hπ h1 h2 h3 hy
  obtain ⟨α, β, hβ, he⟩ := hLR y
  obtain ⟨α', β', c, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' α β hβ
  have hc : algebraMap R Ω c ≠ 0 := fun h => left_ne_zero_of_mul hβ (hinj (by rw [h, map_zero]))
  have he' : ι y * algebraMap R Ω β' = algebraMap R Ω α' := by
    apply mul_left_cancel₀ hc
    rw [← map_mul, ← he, map_mul]; ring
  by_cases hu : IsUnit β'
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    exact ⟨α' * v, by rw [map_mul, ← he', mul_assoc, ← map_mul, hv, map_one, mul_one]⟩
  · obtain ⟨q, hq, hqβ⟩ := WfDvdMonoid.exists_irreducible_factor hu (right_ne_zero_of_mul hβ)
    have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.1 hq
    obtain ⟨a, b, hb, e⟩ := hW q hqp
    have e2 : α' * b = a * β' := hinj (by rw [map_mul, map_mul, ← he', ← e]; ring)
    have : q ∣ α' := (hqp.dvd_or_dvd (e2 ▸ hqβ.mul_left a)).resolve_right hb
    exact absurd (hrel this hqβ) hqp.not_isUnit

end Foliation.AllRanks.Local.IndEtale
