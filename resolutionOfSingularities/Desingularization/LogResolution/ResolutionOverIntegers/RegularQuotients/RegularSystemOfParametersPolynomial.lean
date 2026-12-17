import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing
universe u
namespace RegularParametersOfPolynomialRing

theorem sum_smul_toCotangent {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R)
    (h : ∀ l, x l ∈ maximalIdeal R) (c : Fin s → R) :
    ∑ l, (residue R (c l)) • (maximalIdeal R).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal R).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
  have : (⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ : maximalIdeal R) =
      ∑ l, c l • (⟨x l, h l⟩ : maximalIdeal R) := by
    ext; simp
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]
  rfl

theorem isPartOfRegularSystemOfParameters_iff {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R) :
    IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal R) ∧
      ∀ c : Fin s → R, ∑ l, c l * x l ∈ maximalIdeal R ^ 2 → ∀ l, c l ∈ maximalIdeal R := by
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue R (c l)) (by
      rw [sum_smul_toCotangent x h c, Ideal.toCotangent_eq_zero]; exact hc) l
    simpa [residue_eq_zero_iff] using this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => Ideal.Quotient.mk_surjective (g l)
    have hg' : ∑ l, (residue R (c l)) • (maximalIdeal R).toCotangent ⟨x l, h l⟩ = 0 := by
      rw [← hg]
      exact Finset.sum_congr rfl fun l _ => by rw [show residue R (c l) = g l from hcg l]
    rw [sum_smul_toCotangent x h c, Ideal.toCotangent_eq_zero] at hg'
    have := hc c hg' l
    rw [← hcg l]
    exact (residue_eq_zero_iff _).mpr this

end RegularParametersOfPolynomialRing
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing Polynomial
universe u
namespace RegularParametersOfPolynomialRing

theorem mem_map_C_of_sum_mul_C_mem_map_C {R : Type u} [CommRing R] {s : ℕ} (I J : Ideal R) (x : Fin s → R)
    (hx : ∀ c : Fin s → R, ∑ l, c l * x l ∈ J → ∀ l, c l ∈ I) (g : Fin s → R[X])
    (hg : ∑ l, g l * C (x l) ∈ Ideal.map C J) : ∀ l, g l ∈ Ideal.map (C : R →+* R[X]) I := by
  intro l
  rw [Ideal.mem_map_C_iff] at hg ⊢
  intro n
  refine hx (fun l => (g l).coeff n) ?_ l
  have := hg n
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C] using this

theorem modByMonic_mem_map {R : Type u} [CommRing R] (I : Ideal R) {f : R[X]} (hf : f.Monic) {b : R[X]}
    (hb : b ∈ Ideal.map (C : R →+* R[X]) I) : b %ₘ f ∈ Ideal.map (C : R →+* R[X]) I := by
  have key : ∀ p : R[X], p ∈ Ideal.map (C : R →+* R[X]) I ↔ p.map (Ideal.Quotient.mk I) = 0 := by
    intro p
    rw [← Polynomial.coe_mapRingHom, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker]
  rw [key] at hb ⊢
  rw [Polynomial.map_modByMonic _ hf, hb, Polynomial.zero_modByMonic]

theorem sup_sq_le_sq_sup {R : Type u} [CommRing R] (J K : Ideal R) : (J ⊔ K) ^ 2 ≤ J ^ 2 ⊔ K := by
  rw [pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  have h1 : J * K ≤ K := Ideal.mul_le_right
  have h2 : K * J ≤ K := Ideal.mul_le_left
  have h3 : K * K ≤ K := Ideal.mul_le_left
  exact sup_le (sup_le (le_sup_of_le_left (pow_two J).ge) (le_sup_of_le_right h1))
    (sup_le (le_sup_of_le_right h2) (le_sup_of_le_right h3))

theorem mem_of_sum_mul_C_mem_sq {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R)
    (hx : ∀ c : Fin s → R, ∑ l, c l * x l ∈ maximalIdeal R ^ 2 → ∀ l, c l ∈ maximalIdeal R)
    (Q : Ideal R[X]) [Q.IsPrime] (hQ : Q.comap C = maximalIdeal R) (g : Fin s → R[X])
    (hg : ∑ l, g l * C (x l) ∈ Q ^ 2) : ∀ l, g l ∈ Q := by
  by_cases hne : Q = (Q.comap C).map C
  · rw [hne, hQ, ← Ideal.map_pow] at hg
    intro l
    have := mem_map_C_of_sum_mul_C_mem_map_C _ _ x hx g hg l
    rwa [← hQ, ← hne] at this
  · have hmax : (Q.comap C).IsMaximal := by rw [hQ]; exact maximalIdeal.isMaximal R
    obtain ⟨f, hf, hQf⟩ := Polynomial.exists_monic_span_sup_map_eq R Q hmax hne
    rw [hQ] at hQf
    have hfQ : f ∈ Q := by rw [hQf]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
    have hmQ : Ideal.map (C : R →+* R[X]) (maximalIdeal R) ≤ Q := by rw [hQf]; exact le_sup_left
    have h2 : ∑ l, g l * C (x l) ∈ Ideal.map (C : R →+* R[X]) (maximalIdeal R ^ 2) ⊔ Ideal.span {f} := by
      rw [Ideal.map_pow]
      have := sup_sq_le_sq_sup (Ideal.map (C : R →+* R[X]) (maximalIdeal R)) (Ideal.span {f})
      rw [← hQf] at this
      exact this hg
    obtain ⟨b, hb, k, hk, hbk⟩ := Submodule.mem_sup.mp h2
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hk
    have hmod : ∑ l, (g l %ₘ f) * C (x l) = b %ₘ f := by
      have e1 : ∀ p : R[X], p %ₘ f = Polynomial.modByMonicHom f p := fun p => rfl
      have e2 : ∀ l, g l * C (x l) = x l • g l := fun l => by rw [Polynomial.smul_eq_C_mul, mul_comm]
      have e3 : ∀ l, (g l %ₘ f) * C (x l) = x l • (g l %ₘ f) := fun l => by
        rw [Polynomial.smul_eq_C_mul, mul_comm]
      have hs : (∑ l, g l * C (x l)) %ₘ f = ∑ l, (g l %ₘ f) * C (x l) := by
        simp_rw [e2, e3, e1, map_sum, map_smul]
      rw [← hs, ← hbk, e1 (b + d * f), map_add, ← e1, ← e1,
        (Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_left f d), add_zero]
    have hb' := modByMonic_mem_map _ hf hb
    rw [← hmod] at hb'
    intro l
    have hl := mem_map_C_of_sum_mul_C_mem_map_C _ _ x hx (fun l => g l %ₘ f) hb' l
    rw [← Polynomial.modByMonic_add_div (g l) f]
    exact Q.add_mem (hmQ hl) (Q.mul_mem_right _ hfQ)

end RegularParametersOfPolynomialRing
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing Polynomial
universe u
namespace RegularParametersOfPolynomialRing

theorem isPartOfRegularSystemOfParameters_algebraMap_atPrime {T : Type u} [CommRing T] (Q : Ideal T) [Q.IsPrime] {s : ℕ} (y : Fin s → T)
    (hy : ∀ l, y l ∈ Q) (hc : ∀ g : Fin s → T, ∑ l, g l * y l ∈ Q ^ 2 → ∀ l, g l ∈ Q) :
    IsPartOfRegularSystemOfParameters (fun l => algebraMap T (Localization.AtPrime Q) (y l)) := by
  rw [isPartOfRegularSystemOfParameters_iff]
  refine ⟨fun l => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q (y l)).mpr (hy l), ?_⟩
  intro c hcm l
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ c
  choose a ha using fun l => hb l (Finset.mem_univ l)
  have hsum : algebraMap T (Localization.AtPrime Q) (∑ l, a l * y l) ∈
      maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    have : algebraMap T (Localization.AtPrime Q) (∑ l, a l * y l) =
        algebraMap T (Localization.AtPrime Q) (b : T) *
          ∑ l, c l * algebraMap T (Localization.AtPrime Q) (y l) := by
      simp only [map_sum, map_mul, ha, Algebra.smul_def, Finset.mul_sum, mul_assoc]
    rw [this]; exact Ideal.mul_mem_left _ _ hcm
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at hsum
  obtain ⟨⟨⟨i, hi⟩, ⟨u, hu⟩⟩, heq⟩ := hsum
  simp only at heq
  rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at heq
  obtain ⟨⟨w, hw⟩, hw'⟩ := heq
  simp only at hw'
  have hmem : ∑ l, (w * u * a l) * y l ∈ Q ^ 2 := by
    have : ∑ l, (w * u * a l) * y l = w * ((∑ l, a l * y l) * u) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, hw']; exact Ideal.mul_mem_left _ _ hi
  have hal : a l ∈ Q := by
    have h1 := hc _ hmem l
    rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h2 | h2
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h3 | h3
      · exact absurd h3 hw
      · exact absurd h3 hu
    · exact h2
  have hA : algebraMap T (Localization.AtPrime Q) (a l) ∈ maximalIdeal (Localization.AtPrime Q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q (a l)).mpr hal
  rw [ha l, Algebra.smul_def] at hA
  rcases (maximalIdeal.isMaximal (Localization.AtPrime Q)).isPrime.mem_or_mem hA with h | h
  · exact absurd ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q (b : T)).mp h) b.2
  · exact h

end RegularParametersOfPolynomialRing
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing Polynomial
universe u
namespace RegularParametersOfPolynomialRing

attribute [local instance] Polynomial.algebra in
theorem isRegularLocalRing_polynomial_and_parameters {B : Type u} [CommRing B] (p : Ideal B[X]) [p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (p.comap C))) {s : ℕ} (x : Fin s → B)
    (hx : IsPartOfRegularSystemOfParameters (fun l => algebraMap B (Localization.AtPrime (p.comap C)) (x l))) :
    IsRegularLocalRing (Localization.AtPrime p) ∧
      IsPartOfRegularSystemOfParameters (fun l => algebraMap B[X] (Localization.AtPrime p) (C (x l))) := by
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap B[X] S)
  have disj : Disjoint (pc : Set B[X]) (p : Set B[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have hunder : pS.comap (algebraMap B[X] S) = p := IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj
  have eq : Ideal.comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (Ideal.comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq B (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq B B[X] (Localization.AtPrime q)[X], ← Ideal.comap_comap,
      ← Ideal.under_def B[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  refine ⟨?_, ?_⟩
  · have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
        (Localization.AtPrime pS) pS
      exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
    have := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal _ pS eq
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
      (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv
  · have hx' := (isPartOfRegularSystemOfParameters_iff _).mp hx
    refine isPartOfRegularSystemOfParameters_algebraMap_atPrime p (fun l => C (x l)) (fun l => ?_) ?_
    · have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q (x l)).mp (hx'.1 l)
      exact this
    · intro g hg l
      have hmap : ∑ l, algebraMap B[X] S (g l) * C (algebraMap B (Localization.AtPrime q) (x l)) ∈ pS ^ 2 := by
        have := Ideal.mem_map_of_mem (algebraMap B[X] S) hg
        rw [Ideal.map_pow] at this
        simpa [map_sum, map_mul, S, pS] using this
      have := mem_of_sum_mul_C_mem_sq _ hx'.2 pS eq _ hmap l
      rw [← hunder]
      exact this

end RegularParametersOfPolynomialRing
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing
universe u
namespace RegularParametersOfPolynomialRing

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (e : R ≃+* R') {s : ℕ} (x : Fin s → R) (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  rw [isPartOfRegularSystemOfParameters_iff] at hx ⊢
  have hm : ∀ z, e z ∈ maximalIdeal R' ↔ z ∈ maximalIdeal R := fun z => by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map]
  refine ⟨fun l => (hm _).mpr (hx.1 l), fun c hc l => ?_⟩
  have h2 : ∑ l, e.symm (c l) * x l ∈ maximalIdeal R ^ 2 := by
    rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, Ideal.mem_map_of_equiv] at hc
    obtain ⟨w, hw, hwe⟩ := hc
    have : w = ∑ l, e.symm (c l) * x l := by
      apply e.injective
      rw [hwe, map_sum]
      simp only [map_mul, RingEquiv.apply_symm_apply]
    rwa [← this]
  have := hx.2 _ h2 l
  rw [← hm, RingEquiv.apply_symm_apply] at this
  exact this

theorem isRegularLocalRing_and_parameters_of_ringEquiv {T T' : Type u} [CommRing T] [CommRing T'] (φ : T ≃+* T') (Q : Ideal T) [Q.IsPrime]
    (Q' : Ideal T') [Q'.IsPrime] (hQ' : Q.comap (φ.symm : T' →+* T) = Q') {s : ℕ} (y : Fin s → T)
    (h : IsRegularLocalRing (Localization.AtPrime Q') ∧
      IsPartOfRegularSystemOfParameters (fun l => algebraMap T' (Localization.AtPrime Q') (φ (y l)))) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      IsPartOfRegularSystemOfParameters (fun l => algebraMap T (Localization.AtPrime Q) (y l)) := by
  have H : Q.primeCompl.map φ.toMonoidHom = Q'.primeCompl := by
    ext z
    subst hQ'
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro hz; exact ⟨φ.symm z, hz, by simp⟩
  let e : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    IsLocalization.ringEquivOfRingEquiv _ _ φ H
  obtain ⟨hr, hp⟩ := h
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  have := isPartOfRegularSystemOfParameters_map_ringEquiv e.symm _ hp
  convert this using 2 with l
  rw [eq_comm, RingEquiv.symm_apply_eq]
  exact (IsLocalization.ringEquivOfRingEquiv_eq H (y l)).symm

theorem isRegularLocalRing_mvPolynomial_and_parameters (e : ℕ) : ∀ (A : Type u) [CommRing A] (q : Ideal A) [q.IsPrime]
    (Q : Ideal (MvPolynomial (Fin e) A)) [Q.IsPrime] (s : ℕ) (x : Fin s → A),
    Q.comap MvPolynomial.C = q → IsRegularLocalRing (Localization.AtPrime q) →
    IsPartOfRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime q) (x l)) →
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      IsPartOfRegularSystemOfParameters (fun l => algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime Q) (MvPolynomial.C (x l))) := by
  induction e with
  | zero =>
    intro A _ q _ Q _ s x hQ hreg hx
    let φ := (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv
    have hQ' : Q.comap (φ.symm : A →+* MvPolynomial (Fin 0) A) = q := by
      rw [← hQ]; ext a
      simp only [Ideal.mem_comap]
      have := (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.commutes a
      simp only [Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.algebraMap_eq] at this
      change (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm a ∈ Q ↔ _
      rw [this]
    refine isRegularLocalRing_and_parameters_of_ringEquiv φ Q q hQ' _ ⟨hreg, ?_⟩
    convert hx using 3 with l
    simp only [φ, AlgEquiv.coe_ringEquiv, MvPolynomial.isEmptyAlgEquiv_apply]
    exact MvPolynomial.coeff_zero_C _
  | succ e ih =>
    intro A _ q _ Q _ s x hQ hreg hx
    let φ := (MvPolynomial.finSuccEquiv A e).toRingEquiv
    let Q' := Q.comap (φ.symm : Polynomial (MvPolynomial (Fin e) A) →+* MvPolynomial (Fin (e + 1)) A)
    have hφC : ∀ a : A, φ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
      simp [φ, MvPolynomial.finSuccEquiv_apply]
    have hQ1 : (Q'.comap Polynomial.C).comap MvPolynomial.C = q := by
      rw [← hQ]; ext a
      simp only [Ideal.mem_comap, Q']
      have : φ.symm (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a := by
        rw [RingEquiv.symm_apply_eq, hφC]
      change φ.symm (Polynomial.C (MvPolynomial.C a)) ∈ Q ↔ _
      rw [this]
    obtain ⟨hr1, hp1⟩ := ih A q (Q'.comap Polynomial.C) s x hQ1 hreg hx
    have := isRegularLocalRing_polynomial_and_parameters Q' hr1 (fun l => MvPolynomial.C (x l)) hp1
    refine isRegularLocalRing_and_parameters_of_ringEquiv φ Q Q' rfl _ ?_
    convert this using 4 with l
    exact hφC (x l)

end RegularParametersOfPolynomialRing

theorem partRegularSystemOfParametersMvPolynomial : PartRegularSystemOfParametersMvPolynomial.{u} := by
  intro A _ _ e q _ Q _ s x hQ hreg hx
  exact RegularParametersOfPolynomialRing.isRegularLocalRing_mvPolynomial_and_parameters e A q Q s x hQ hreg hx

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
