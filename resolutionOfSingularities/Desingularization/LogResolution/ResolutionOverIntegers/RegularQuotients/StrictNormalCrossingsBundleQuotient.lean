import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.StrictNormalCrossingsBundleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing
universe u
namespace SymmetricQuotientStrictNormalCrossings

theorem exists_localization_ringEquiv_of_away_bijective {R D : Type u} [CommRing R] [CommRing D] (θ : R →+* D) (t : R)
    (hsurj : ∀ d : D, ∃ (k : ℕ) (a : R), θ t ^ k * d = θ a)
    (hinj : ∀ a : R, θ a = 0 → ∃ k : ℕ, t ^ k * a = 0)
    (Q : Ideal D) [Q.IsPrime] (ht : θ t ∉ Q) :
    ∃ e : Localization.AtPrime (Q.comap θ) ≃+* Localization.AtPrime Q,
      ∀ a, e (algebraMap R _ a) = algebraMap D _ (θ a) := by
  let _ : Algebra R (Localization.AtPrime Q) := ((algebraMap D (Localization.AtPrime Q)).comp θ).toAlgebra
  have hmap : ∀ a, algebraMap R (Localization.AtPrime Q) a = algebraMap D _ (θ a) := fun a => rfl
  have hpow : ∀ k : ℕ, θ t ^ k ∉ Q := fun k => Q.primeCompl.pow_mem ht k
  have : IsLocalization (Q.comap θ).primeCompl (Localization.AtPrime Q) := by
    constructor
    constructor
    · rintro ⟨s, hs⟩
      rw [hmap]
      exact IsLocalization.map_units (Localization.AtPrime Q) (⟨θ s, hs⟩ : Q.primeCompl)
    · intro z
      obtain ⟨⟨d, u⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
      obtain ⟨k, a, ha⟩ := hsurj d
      obtain ⟨l, b, hb⟩ := hsurj (u : D)
      have hbQ : θ (b * t ^ k) ∉ Q := by
        rw [map_mul, map_pow, ← hb]
        exact Q.primeCompl.mul_mem (Q.primeCompl.mul_mem (hpow l) u.2) (hpow k)
      refine ⟨⟨a * t ^ l, ⟨b * t ^ k, hbQ⟩⟩, ?_⟩
      simp only [hmap, map_mul, map_pow]
      rw [← ha, ← hb]
      simp only [map_mul, map_pow] at hz ⊢
      rw [← hz]
      ring
    · intro a b hab
      rw [hmap, hmap] at hab
      obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists Q.primeCompl _).mp hab
      obtain ⟨k, c', hc''⟩ := hsurj c
      have h0 : θ (c' * (a - b)) = 0 := by
        rw [map_mul, ← hc'', map_sub]
        simp only at hc'
        linear_combination θ t ^ k * hc'
      obtain ⟨l, hl⟩ := hinj _ h0
      have hmem : t ^ l * c' ∈ (Q.comap θ).primeCompl := by
        show θ (t ^ l * c') ∉ Q
        rw [map_mul, ← hc'', map_pow]
        exact Q.primeCompl.mul_mem (hpow l) (Q.primeCompl.mul_mem (hpow k) hc)
      refine ⟨⟨t ^ l * c', hmem⟩, ?_⟩
      simp only
      linear_combination hl
  refine ⟨(IsLocalization.algEquiv (Q.comap θ).primeCompl (Localization.AtPrime (Q.comap θ))
    (Localization.AtPrime Q)).toRingEquiv, fun a => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  rfl

theorem isPartOfRegularSystemOfParameters_units_mul {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R) (u : Fin s → R)
    (hu : ∀ l, IsUnit (u l)) (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => u l * x l) := by
  rw [RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_iff] at hx ⊢
  refine ⟨fun l => Ideal.mul_mem_left _ _ (hx.1 l), fun c hc l => ?_⟩
  have := hx.2 (fun l => c l * u l) (by simpa [mul_assoc] using hc) l
  have hm := (hu l).unit.inv_mul
  by_contra hcl
  apply hcl
  have : c l * u l * ↑(hu l).unit⁻¹ ∈ maximalIdeal R := Ideal.mul_mem_right _ _ this
  rw [mul_assoc] at this
  rwa [IsUnit.mul_val_inv, mul_one] at this

theorem span_singleton_map_eq_of_span_singleton_eq {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {a b : R}
    (h : Ideal.span {a} = Ideal.span {b}) : Ideal.span {f a} = Ideal.span {f b} := by
  have := congrArg (Ideal.map f) h
  simpa [Ideal.map_span, Set.image_singleton] using this

theorem exists_numerators_isPartOfRegularSystemOfParameters {A : Type u} [CommRing A] (q : Ideal A) [q.IsPrime] (g : A) {s : ℕ}
    (x : Fin s → Localization.AtPrime q) (α : Fin s → ℕ) (hx : IsPartOfRegularSystemOfParameters x)
    (hg : Ideal.span {algebraMap A _ g} = Ideal.span {∏ l, x l ^ α l}) :
    ∃ a : Fin s → A, IsPartOfRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime q) (a l)) ∧
      Ideal.span {algebraMap A (Localization.AtPrime q) g} =
        Ideal.span {∏ l, algebraMap A (Localization.AtPrime q) (a l) ^ α l} := by
  choose p hp using fun l => IsLocalization.surj q.primeCompl (x l)
  have hu : ∀ l, IsUnit (algebraMap A (Localization.AtPrime q) ((p l).2 : A)) :=
    fun l => IsLocalization.map_units _ (p l).2
  refine ⟨fun l => (p l).1, ?_, ?_⟩
  · have := isPartOfRegularSystemOfParameters_units_mul x (fun l => algebraMap A _ ((p l).2 : A)) hu hx
    convert this using 2 with l
    rw [← hp l, mul_comm]
  · rw [hg]
    have : (∏ l, algebraMap A (Localization.AtPrime q) (p l).1 ^ α l) =
        (∏ l, algebraMap A (Localization.AtPrime q) ((p l).2 : A) ^ α l) * ∏ l, x l ^ α l := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← hp l, mul_pow, mul_comm]
    rw [this, Ideal.span_singleton_mul_left_unit]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun l _ => (hu l).pow _)

theorem isSncAtPrime_C_mvPolynomial {A : Type u} [CommRing A] [IsNoetherianRing A] (e : ℕ) (q : Ideal A) [q.IsPrime]
    (Q : Ideal (MvPolynomial (Fin e) A)) [Q.IsPrime] (hQ : Q.comap MvPolynomial.C = q) (g : A)
    (h : IsSncAtPrime q g) : IsSncAtPrime Q (MvPolynomial.C g) := by
  obtain ⟨hreg, s, x, α, hx, hα, hg⟩ := h
  obtain ⟨a, ha, hga⟩ := exists_numerators_isPartOfRegularSystemOfParameters q g x α hx hg
  obtain ⟨hreg', hx'⟩ := partRegularSystemOfParametersMvPolynomial A e q Q s a hQ hreg ha
  refine ⟨hreg', s, _, α, hx', hα, ?_⟩
  have := span_singleton_map_eq_of_span_singleton_eq (Localization.localRingHom q Q MvPolynomial.C hQ.symm) hga
  simpa [map_prod, map_pow, Localization.localRingHom_to_map] using this

theorem isSncAtPrime_map_of_ringEquiv_localization {R D : Type u} [CommRing R] [CommRing D] (θ : R →+* D) (Q₁ : Ideal R) [Q₁.IsPrime]
    (Q₂ : Ideal D) [Q₂.IsPrime] (e : Localization.AtPrime Q₁ ≃+* Localization.AtPrime Q₂)
    (he : ∀ a, e (algebraMap R _ a) = algebraMap D _ (θ a)) (g : R) (h : IsSncAtPrime Q₁ g) :
    IsSncAtPrime Q₂ (θ g) := by
  obtain ⟨hreg, s, x, α, hx, hα, hg⟩ := h
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, s, fun l => e (x l), α, RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_map_ringEquiv e x hx, hα, ?_⟩
  have := span_singleton_map_eq_of_span_singleton_eq e.toRingHom hg
  simpa [map_prod, map_pow, he] using this

section
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} {A : Type u} [CommRing A]
open MvPolynomial

noncomputable def toSymQuotient (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) :
    A →+* PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E :=
  ψ₀.liftOfSurjective hs ⟨(Ideal.Quotient.mk (symmetricAlgebraIdeal II E)).comp (symInclusion (m' := m')).toRingHom, by
    rw [hk]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)⟩

theorem toSymQuotient_apply (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (p : PresentationRing Λ r N₀) :
    toSymQuotient ψ₀ hs II E hk (ψ₀ p) = Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') p) :=
  RingHom.liftOfSurjective_comp_apply ψ₀ hs _ p

noncomputable def polynomialToSymQuotient (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m')) :
    MvPolynomial (Fin J.card) A →+* PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E :=
  eval₂Hom (toSymQuotient ψ₀ hs II E hk) (fun k => Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar (J.equivFin.symm k).1))

noncomputable def toPolynomialOverQuotient (ψ₀ : PresentationRing Λ r N₀ →+* A) (J : Finset (Fin m')) :
    MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ →+* MvPolynomial (Fin J.card) A :=
  eval₂Hom (C.comp (ψ₀.comp C)) (Sum.elim (fun i => C (ψ₀ (X (Sum.inl i))))
    (Sum.elim (fun y => C (ψ₀ (X (Sum.inr y)))) (fun j => X (J.equivFin j))))

theorem polynomialToSymQuotient_C (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m'))
    (p : PresentationRing Λ r N₀) :
    polynomialToSymQuotient ψ₀ hs II E hk J (C (ψ₀ p)) = Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') p) := by
  rw [polynomialToSymQuotient, eval₂Hom_C, toSymQuotient_apply]

theorem toPolynomialOverQuotient_symBaseInclusion (ψ₀ : PresentationRing Λ r N₀ →+* A) (J : Finset (Fin m')) (p : PresentationRing Λ r N₀) :
    toPolynomialOverQuotient ψ₀ J (symBaseInclusion J p) = C (ψ₀ p) := by
  have : (toPolynomialOverQuotient ψ₀ J).comp (symBaseInclusion J).toRingHom = C.comp ψ₀ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [toPolynomialOverQuotient, symBaseInclusion]
    · rintro (i | y) <;> simp [toPolynomialOverQuotient, symBaseInclusion]
  exact RingHom.congr_fun this p

theorem polynomialToSymQuotient_toPolynomialOverQuotient (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m'))
    (b : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ) :
    polynomialToSymQuotient ψ₀ hs II E hk J (toPolynomialOverQuotient ψ₀ J b) = Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symSubsetEval J b) := by
  have : (polynomialToSymQuotient ψ₀ hs II E hk J).comp (toPolynomialOverQuotient ψ₀ J) =
      (Ideal.Quotient.mk (symmetricAlgebraIdeal II E)).comp (symSubsetEval J).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, toPolynomialOverQuotient, eval₂Hom_C]
      rw [polynomialToSymQuotient_C]
      simp [symInclusion, symSubsetEval]
    · rintro (i | y | j)
      · simp only [RingHom.comp_apply, toPolynomialOverQuotient, eval₂Hom_X', Sum.elim_inl]
        rw [polynomialToSymQuotient_C]
        simp [symInclusion, symSubsetEval]
      · simp only [RingHom.comp_apply, toPolynomialOverQuotient, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
        rw [polynomialToSymQuotient_C]
        simp [symInclusion, symSubsetEval]
      · simp [polynomialToSymQuotient, toPolynomialOverQuotient, symSubsetEval]
  exact RingHom.congr_fun this b

end

section
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} {A : Type u} [CommRing A]
open MvPolynomial

theorem exists_pow_mul_add_mem_range {R D : Type u} [CommRing R] [CommRing D] (θ : R →+* D) (t : R) {d d' : D}
    (h : ∃ k : ℕ, θ t ^ k * d ∈ θ.range) (h' : ∃ k : ℕ, θ t ^ k * d' ∈ θ.range) :
    ∃ k : ℕ, θ t ^ k * (d + d') ∈ θ.range := by
  obtain ⟨k, a, ha⟩ := h
  obtain ⟨l, b, hb⟩ := h'
  refine ⟨k + l, t ^ l * a + t ^ k * b, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hb]
  ring

theorem exists_pow_mul_mul_mem_range {R D : Type u} [CommRing R] [CommRing D] (θ : R →+* D) (t : R) {d d' : D}
    (h : ∃ k : ℕ, θ t ^ k * d ∈ θ.range) (h' : ∃ k : ℕ, θ t ^ k * d' ∈ θ.range) :
    ∃ k : ℕ, θ t ^ k * (d * d') ∈ θ.range := by
  obtain ⟨k, a, ha⟩ := h
  obtain ⟨l, b, hb⟩ := h'
  refine ⟨k + l, a * b, ?_⟩
  rw [map_mul, ha, hb]
  ring

theorem toPolynomialOverQuotient_surjective (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (J : Finset (Fin m'))
    (f : MvPolynomial (Fin J.card) A) : ∃ b, toPolynomialOverQuotient ψ₀ J b = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p, rfl⟩ := hs a
    exact ⟨symBaseInclusion J p, toPolynomialOverQuotient_symBaseInclusion ψ₀ J p⟩
  | add f g hf hg =>
    obtain ⟨b, rfl⟩ := hf
    obtain ⟨c, rfl⟩ := hg
    exact ⟨b + c, map_add _ _ _⟩
  | mul_X f k hf =>
    obtain ⟨b, rfl⟩ := hf
    exact ⟨b * X (Sum.inr (Sum.inr (J.equivFin.symm k))), by simp [toPolynomialOverQuotient]⟩

theorem polynomialToSymQuotient_X (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m'))
    (j : Fin m') (hj : j ∈ J) :
    polynomialToSymQuotient ψ₀ hs II E hk J (X (J.equivFin ⟨j, hj⟩)) = Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar j) := by
  simp [polynomialToSymQuotient]

theorem exists_pow_mul_mem_range_polynomialToSymQuotient (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m'))
    (h : PresentationRing Λ r N₀)
    (hgen : ∀ i, i ∉ J → ∃ (k : ℕ) (c : Fin m' → PresentationRing Λ r N₀),
      symInclusion (m' := m') h ^ k * symVar i - ∑ j ∈ J, symInclusion (m' := m') (c j) * symVar j ∈ symmetricAlgebraIdeal II E)
    (d : PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) :
    ∃ k : ℕ, polynomialToSymQuotient ψ₀ hs II E hk J (C (ψ₀ h)) ^ k * d ∈ (polynomialToSymQuotient ψ₀ hs II E hk J).range := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective d
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, C (ψ₀ (C a)), by rw [polynomialToSymQuotient_C]; simp [symInclusion]⟩
  | add p q hp hq =>
    rw [map_add]
    exact exists_pow_mul_add_mem_range _ _ hp hq
  | mul_X p n hp =>
    rw [map_mul]
    refine exists_pow_mul_mul_mem_range _ _ hp ?_
    rcases n with i | y
    · exact ⟨0, C (ψ₀ (X (Sum.inl i))), by rw [polynomialToSymQuotient_C]; simp [symInclusion]⟩
    · induction y using Fin.addCases with
      | left y => exact ⟨0, C (ψ₀ (X (Sum.inr y))), by rw [polynomialToSymQuotient_C]; simp [symInclusion]⟩
      | right j =>
        by_cases hj : j ∈ J
        · exact ⟨0, X (J.equivFin ⟨j, hj⟩), by rw [polynomialToSymQuotient_X]; simp [symVar]⟩
        · obtain ⟨k, c, hc⟩ := hgen j hj
          refine ⟨k, ?_⟩
          have h3 := Ideal.Quotient.eq.mpr hc
          rw [map_mul, map_pow, map_sum] at h3
          rw [polynomialToSymQuotient_C]
          change Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') h) ^ k *
            Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar j) ∈ _
          rw [h3]
          refine Subring.sum_mem _ fun j' hj' => ?_
          rw [map_mul]
          exact Subring.mul_mem _ (RingHom.mem_range.mpr ⟨C (ψ₀ (c j')), polynomialToSymQuotient_C ψ₀ hs II E hk J _⟩)
            (RingHom.mem_range.mpr ⟨X (J.equivFin ⟨j', hj'⟩), polynomialToSymQuotient_X ψ₀ hs II E hk J j' hj'⟩)

theorem exists_pow_mul_eq_zero_of_polynomialToSymQuotient_eq_zero (ψ₀ : PresentationRing Λ r N₀ →+* A) (hs : Function.Surjective ψ₀) (II : Ideal (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hk : RingHom.ker ψ₀ = II) (J : Finset (Fin m'))
    (h : PresentationRing Λ r N₀)
    (hinj : ∀ q : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ, symSubsetEval J q ∈ symmetricAlgebraIdeal II E →
      ∃ k : ℕ, symBaseInclusion J h ^ k * q ∈ Ideal.map (symBaseInclusion J) II)
    (f : MvPolynomial (Fin J.card) A) (hf : polynomialToSymQuotient ψ₀ hs II E hk J f = 0) :
    ∃ k : ℕ, C (ψ₀ h) ^ k * f = 0 := by
  obtain ⟨b, rfl⟩ := toPolynomialOverQuotient_surjective ψ₀ hs J f
  rw [polynomialToSymQuotient_toPolynomialOverQuotient, Ideal.Quotient.eq_zero_iff_mem] at hf
  obtain ⟨k, hk'⟩ := hinj b hf
  have hle : Ideal.map (symBaseInclusion J) II ≤ RingHom.ker (toPolynomialOverQuotient ψ₀ J) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : x ∈ RingHom.ker ψ₀ := hk ▸ hx
    rw [RingHom.mem_ker] at hx'
    rw [Ideal.mem_comap, RingHom.mem_ker, toPolynomialOverQuotient_symBaseInclusion, hx', map_zero]
  refine ⟨k, ?_⟩
  have := hle hk'
  rwa [RingHom.mem_ker, map_mul, map_pow, toPolynomialOverQuotient_symBaseInclusion] at this

end

end SymmetricQuotientStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientStrictNormalCrossings in
theorem strictNormalCrossingsLiftsToBundleQuotient : StrictNormalCrossingsLiftsToBundleQuotient.{u} := by
  intro Λ _ _ r N₀ m' A _ ψ₀ II E g hs hk _ _ _ hloc hA Q _
  have hII : ∀ x ∈ II, Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') x) = 0 := fun x hx => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)
  obtain ⟨h, J, hhq, hgen, hinj⟩ := hloc
    (Q.comap ((Ideal.Quotient.mk (symmetricAlgebraIdeal II E)).comp (symInclusion (m' := m')).toRingHom))
    (Ideal.comap_isPrime _ _) (fun x hx => by
      rw [Ideal.mem_comap, RingHom.comp_apply]
      exact (hII x hx) ▸ Q.zero_mem)
  have ht : polynomialToSymQuotient ψ₀ hs II E hk J (MvPolynomial.C (ψ₀ h)) ∉ Q := by
    rw [polynomialToSymQuotient_C]
    exact hhq
  obtain ⟨e, he⟩ := exists_localization_ringEquiv_of_away_bijective (polynomialToSymQuotient ψ₀ hs II E hk J) (MvPolynomial.C (ψ₀ h))
    (fun d => by
      obtain ⟨k, a, ha⟩ := exists_pow_mul_mem_range_polynomialToSymQuotient ψ₀ hs II E hk J h hgen d
      exact ⟨k, a, ha.symm⟩)
    (exists_pow_mul_eq_zero_of_polynomialToSymQuotient_eq_zero ψ₀ hs II E hk J h hinj) Q ht
  have : IsNoetherianRing A := isNoetherianRing_of_surjective _ _ ψ₀ hs
  have h1 := isSncAtPrime_C_mvPolynomial J.card ((Q.comap (polynomialToSymQuotient ψ₀ hs II E hk J)).comap MvPolynomial.C)
    (Q.comap (polynomialToSymQuotient ψ₀ hs II E hk J)) rfl (ψ₀ g) (hA _)
  have h2 := isSncAtPrime_map_of_ringEquiv_localization (polynomialToSymQuotient ψ₀ hs II E hk J) _ Q e he _ h1
  rwa [polynomialToSymQuotient_C] at h2
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
