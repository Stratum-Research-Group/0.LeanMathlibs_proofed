import Mathlib
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.SmoothOverNormal

theorem idempotent_eq_zero_or_one_of_isLocalRing {C : Type*} [CommRing C] [IsLocalRing C] {c : C} (h : c * c = c) : c = 0 ∨ c = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hu | hu
  · right
    exact hu.mul_left_cancel (by rw [h, mul_one])
  · left
    exact hu.mul_left_cancel (by rw [sub_mul, one_mul, h, sub_self, mul_zero])

theorem isField_of_isArtinianRing_of_connected {L : Type*} [CommRing L] [Nontrivial L] [IsArtinianRing L] [IsReduced L]
    (H : ∀ e : L, e * e = e → e = 0 ∨ e = 1) : IsField L := by
  refine ⟨exists_pair_ne L, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : L)
  simp only [smul_eq_mul, mul_one] at hy
  have key : ∀ k : ℕ, x ^ (n + k) * y ^ k = x ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (n + (k + 1)) * y ^ (k + 1) = (x ^ (n + 1) * y) * (x ^ k * y ^ k) := by ring
        _ = x ^ (n + k) * y ^ k := by rw [hy]; ring
        _ = x ^ n := ih
  have he : (x ^ n * y ^ n) * (x ^ n * y ^ n) = x ^ n * y ^ n := by
    calc (x ^ n * y ^ n) * (x ^ n * y ^ n) = (x ^ (n + n) * y ^ n) * y ^ n := by ring
      _ = x ^ n * y ^ n := by rw [key n]
  rcases H _ he with h0 | h1
  · exfalso
    apply hx
    have hxn : x ^ n = 0 := by
      rw [← key n]
      calc x ^ (n + n) * y ^ n = x ^ n * (x ^ n * y ^ n) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact IsNilpotent.eq_zero ⟨n, hxn⟩
  · refine ⟨x ^ n * y ^ (n + 1), ?_⟩
    calc x * (x ^ n * y ^ (n + 1)) = (x ^ (n + 1) * y) * y ^ n := by ring
      _ = 1 := by rw [hy, h1]

end Desingularization.FunctorialResolution.SmoothOverNormal

namespace Desingularization.FunctorialResolution.SmoothOverNormal

private lemma isDomain_and_isIntegrallyClosed_of_field {D L : Type*} [CommRing D] [Field L]
    [Algebra D L] (hinj : Function.Injective (algebraMap D L))
    (hint : ∀ x : L, IsIntegral D x → ∃ d : D, algebraMap D L d = x) :
    IsDomain D ∧ IsIntegrallyClosed D := by
  haveI : IsDomain D := Function.Injective.isDomain (algebraMap D L) hinj
  refine ⟨inferInstance, ?_⟩
  rw [isIntegrallyClosed_iff (FractionRing D)]
  intro x hx
  let φ : FractionRing D →ₐ[D] L := IsFractionRing.liftAlgHom (g := Algebra.ofId D L) hinj
  obtain ⟨d, hd⟩ := hint (φ x) (hx.map φ)
  exact ⟨d, φ.toRingHom.injective (by
    change φ (algebraMap D (FractionRing D) d) = φ x
    rw [AlgHom.commutes, hd])⟩

theorem isNormal_localization_of_etale {P E : Type u} [CommRing P] [CommRing E] [Algebra P E] [IsDomain P]
    [IsIntegrallyClosed P] [Algebra.Etale P E] (q : Ideal E) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let D := Localization.AtPrime q
  let K := FractionRing P
  have hbij : Function.Bijective (TensorProduct.toIntegralClosure P D K) :=
    TensorProduct.toIntegralClosure_bijective_of_tower (S := E)
      TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization q.primeCompl)
  have hbot : integralClosure P K = ⊥ := IsIntegrallyClosed.integralClosure_eq_bot P K
  have hint : ∀ x : D ⊗[P] K, IsIntegral D x → ∃ d : D, algebraMap D (D ⊗[P] K) d = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    have key : ∀ y : D ⊗[P] integralClosure P K, ∃ d : D,
        algebraMap D (D ⊗[P] K) d = (TensorProduct.toIntegralClosure P D K y : D ⊗[P] K) := by
      intro y
      induction y with
      | add a b ha hb =>
        obtain ⟨a', ha'⟩ := ha
        obtain ⟨b', hb'⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, ha', hb']; rfl⟩
      | tmul d c =>
        have hc : (c : K) ∈ (⊥ : Subalgebra P K) := hbot ▸ c.2
        obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hc
        refine ⟨algebraMap P D a * d, ?_⟩
        change _ = d ⊗ₜ[P] (c : K)
        rw [← ha, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def]
    obtain ⟨d, hd⟩ := key y
    exact ⟨d, by rw [hd, hy]⟩
  haveI : Module.Flat E D := IsLocalization.flat D q.primeCompl
  haveI : Module.Flat P D := Module.Flat.trans P E D
  have hinj : Function.Injective (algebraMap D (D ⊗[P] K)) := by
    have h1 : Function.Injective (LinearMap.lTensor D (Algebra.linearMap P K)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective P K)
    intro a b hab
    apply (TensorProduct.rid P D).symm.injective
    apply h1
    simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
    exact hab
  haveI : Nontrivial (D ⊗[P] K) := hinj.nontrivial
  let e := (Algebra.TensorProduct.comm P K D).toRingEquiv
  haveI : Nontrivial (K ⊗[P] D) := e.symm.injective.nontrivial
  haveI := Algebra.FormallyUnramified.finite_of_free K (K ⊗[P] D)
  haveI := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[P] D)
  haveI : IsArtinianRing (K ⊗[P] D) := isArtinian_of_tower K inferInstance
  have hidem : ∀ z : K ⊗[P] D, z * z = z → z = 0 ∨ z = 1 := by
    intro z hz
    have hw : e z * e z = e z := by rw [← map_mul, hz]
    have hwint : IsIntegral D (e z) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), ?_⟩
      simp [Polynomial.eval₂_sub, pow_two, hw]
    obtain ⟨d, hd⟩ := hint _ hwint
    have hdd : d * d = d := hinj (by rw [map_mul, hd, hw])
    rcases idempotent_eq_zero_or_one_of_isLocalRing hdd with h0 | h1
    · left
      apply e.injective
      rw [map_zero, ← hd, h0, map_zero]
    · right
      apply e.injective
      rw [map_one, ← hd, h1, map_one]
  have hfield : IsField (D ⊗[P] K) :=
    MulEquiv.isField (isField_of_isArtinianRing_of_connected hidem) e.symm.toMulEquiv
  letI : Field (D ⊗[P] K) := hfield.toField
  exact isDomain_and_isIntegrallyClosed_of_field hinj hint

end Desingularization.FunctorialResolution.SmoothOverNormal

namespace Desingularization.FunctorialResolution.SmoothOverNormal

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
  intro n
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

theorem isNormal_localization_of_smooth_of_domain {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra.Smooth A B] (q : Ideal B) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨f, hfq, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := q)
  haveI := isIntegrallyClosed_mvPolynomial_fin A n
  have hdisj : Disjoint (Submonoid.powers f : Set B) (q : Set B) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfq
  let Q : Ideal (Localization.Away f) := q.map (algebraMap B _)
  haveI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_› hdisj
  have hcomap : Q.comap (algebraMap B (Localization.Away f)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) _ ‹_› hdisj
  obtain ⟨h1, h2⟩ := isNormal_localization_of_etale (P := MvPolynomial (Fin n) A) Q
  haveI : IsLocalization.AtPrime (Localization.AtPrime Q) q := by
    have hpc : (Q.comap (algebraMap B (Localization.Away f))).primeCompl = q.primeCompl := by
      ext x
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    have inst : IsLocalization (Q.comap (algebraMap B (Localization.Away f))).primeCompl (Localization.AtPrime Q) :=
      inferInstance
    change IsLocalization q.primeCompl _
    rw [← hpc]
    exact inst
  let e : Localization.AtPrime q ≃+* Localization.AtPrime Q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime Q)).toRingEquiv
  exact ⟨Function.Injective.isDomain e.toRingHom e.injective, IsIntegrallyClosed.of_equiv e.symm⟩

theorem isNormal_localization_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B]
    (hA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal B) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let p := q.comap (algebraMap A B)
  obtain ⟨hd, hic⟩ := hA p
  letI : Algebra B (Localization.AtPrime p ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) (Localization.AtPrime p ⊗[A] B) :=
    IsLocalization.tensorRight _ p.primeCompl
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid B p.primeCompl : Set B) (q : Set B) := by
    rw [Set.disjoint_left]
    intro x hx hxq
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hx
    exact hs hxq
  let Q : Ideal (Localization.AtPrime p ⊗[A] B) := q.map (algebraMap B _)
  haveI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ ‹_› hdisj
  have hcomap : Q.comap (algebraMap B (Localization.AtPrime p ⊗[A] B)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj
  obtain ⟨h1, h2⟩ := isNormal_localization_of_smooth_of_domain
    (A := Localization.AtPrime p) (B := Localization.AtPrime p ⊗[A] B) Q
  haveI : IsLocalization.AtPrime (Localization.AtPrime Q) q := by
    have hpc : (Q.comap (algebraMap B (Localization.AtPrime p ⊗[A] B))).primeCompl = q.primeCompl := by
      ext x
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    have inst : IsLocalization (Q.comap (algebraMap B (Localization.AtPrime p ⊗[A] B))).primeCompl (Localization.AtPrime Q) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (M := Algebra.algebraMapSubmonoid B p.primeCompl) (T := Localization.AtPrime Q) (p := Q)
    change IsLocalization q.primeCompl _
    rw [← hpc]
    exact inst
  let e : Localization.AtPrime q ≃+* Localization.AtPrime Q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime Q)).toRingEquiv
  exact ⟨Function.Injective.isDomain e.toRingHom e.injective, IsIntegrallyClosed.of_equiv e.symm⟩

end Desingularization.FunctorialResolution.SmoothOverNormal
