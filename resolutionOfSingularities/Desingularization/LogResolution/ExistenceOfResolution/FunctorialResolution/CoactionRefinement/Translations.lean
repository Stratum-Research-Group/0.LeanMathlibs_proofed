import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.Translations
universe u

section

open LaurentPolynomial

section

variable {R S : Type u} [CommRing R] [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single (f : R →+* S) (γ : Sˣ) (l : ℤ) (r : R) :
    LaurentPolynomial.eval₂ f γ (AddMonoidAlgebra.single l r) = f r * ((γ ^ l : Sˣ) : S) := by
  rw [single_eq_C_mul_T, eval₂_C_mul_T]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_eq_sum (f : R →+* S) (γ : Sˣ) (p : LaurentPolynomial R) :
    LaurentPolynomial.eval₂ f γ p = p.coeff.sum (fun l a => f a * ((γ ^ l : Sˣ) : S)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  rw [map_finsuppSum]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single]

end

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate (ρ : A →+* LaurentPolynomial A) {K : Type u} [CommRing K] (x : A →+* K) (γ : Kˣ) : A →+* K :=
  (LaurentPolynomial.eval₂ x γ).comp ρ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_coeff (ρ : A →+* LaurentPolynomial A)
    (hca : ∀ (a : A) (l : ℤ), ρ ((ρ a).coeff l) = AddMonoidAlgebra.single l ((ρ a).coeff l))
    {K : Type u} [CommRing K] (x : A →+* K) (γ : Kˣ) (a : A) (l : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ ((ρ a).coeff l) = x ((ρ a).coeff l) * ((γ ^ l : Kˣ) : K) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate, RingHom.comp_apply, hca, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_eq_sum (ρ : A →+* LaurentPolynomial A) {K : Type u} [CommRing K] (x : A →+* K) (γ : Kˣ) (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ a = (ρ a).coeff.sum (fun l b => x b * ((γ ^ l : Kˣ) : K)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_eq_sum]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_translate_inv (ρ : A →+* LaurentPolynomial A)
    (hcu : ∀ a : A, (ρ a).coeff.sum (fun _ b => b) = a)
    (hca : ∀ (a : A) (l : ℤ), ρ ((ρ a).coeff l) = AddMonoidAlgebra.single l ((ρ a).coeff l))
    {K : Type u} [CommRing K] (x : A →+* K) (γ : Kˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ) γ⁻¹ = x := by
  ext a
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_eq_sum ρ]
  have e : ∀ l ∈ (ρ a).coeff.support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ ((ρ a).coeff l) * (((γ⁻¹) ^ l : Kˣ) : K) = x ((ρ a).coeff l) := by
    intro l _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_coeff ρ hca, mul_assoc, ← Units.val_mul, inv_zpow', ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      mul_one]
  rw [Finsupp.sum_congr e]
  conv_rhs => rw [← hcu a]
  rw [map_finsuppSum]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.single_zero_eq_C {K0 : Type u} [CommRing K0] (r : K0) :
    (AddMonoidAlgebra.single 0 r : LaurentPolynomial K0) = C r := by
  rw [single_eq_C_mul_T, T_zero, mul_one]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT (K0 : Type u) [CommRing K0] : (LaurentPolynomial K0)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT_zpow (K0 : Type u) [CommRing K0] (a : ℤ) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT K0 ^ a : (LaurentPolynomial K0)ˣ) : LaurentPolynomial K0) = T a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.const_injective {K0 : Type u} [CommRing K0] : Function.Injective (C : K0 →+* LaurentPolynomial K0) := by
  intro a b h
  have := congrArg (fun p : LaurentPolynomial K0 => p.coeff 0) h
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_translate_ne_zero (ρ : A →+* LaurentPolynomial A) (Q : PrimeSpectrum A) (a : A) (l : ℤ)
    (hl : (ρ a).coeff l ∉ Q.asIdeal) :
    ∃ (K : Type u) (_ : Field K) (x : A →+* K) (γ : Kˣ), RingHom.ker x = Q.asIdeal ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ a ≠ 0 := by
  let K0 := FractionRing (A ⧸ Q.asIdeal)
  let x0 : A →+* K0 := (algebraMap (A ⧸ Q.asIdeal) K0).comp (Ideal.Quotient.mk _)
  let L := LaurentPolynomial K0
  let K := FractionRing L
  let ι : L →+* K := algebraMap L K
  have hι : Function.Injective ι := IsFractionRing.injective L K
  let x : A →+* K := ι.comp (C.comp x0)
  let γ : Kˣ := Units.map ι.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT K0)
  have hx0 : RingHom.ker x0 = Q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective (A ⧸ Q.asIdeal) K0), Ideal.mk_ker]
  have hx : RingHom.ker x = Q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ hι, RingHom.ker_comp_of_injective _ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.const_injective, hx0]
  have key : (LaurentPolynomial.eval₂ x γ) = ι.comp (AddMonoidAlgebra.mapRingHom ℤ x0) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro b
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single, zpow_zero, Units.val_one, mul_one]
      change ι (C (x0 b)) = ι (AddMonoidAlgebra.mapRingHom ℤ x0 (AddMonoidAlgebra.single 0 b))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.single_zero_eq_C]
    · intro n
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single, map_one, one_mul, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single, map_one, ← map_zpow]
      change ι ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT K0 ^ n : Lˣ) : L) = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.unitT_zpow]
      rfl
  refine ⟨K, inferInstance, x, γ, hx, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate, RingHom.comp_apply, key, RingHom.comp_apply]
  intro h0
  rw [map_eq_zero_iff _ hι] at h0
  apply hl
  rw [← hx0, RingHom.mem_ker]
  have := congrArg (fun p : LaurentPolynomial K0 => p.coeff l) h0
  rw [AddMonoidAlgebra.coeff_mapRingHom] at this
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.isOpen_orbit_stable (ρ : A →+* LaurentPolynomial A)
    (hcu : ∀ a : A, (ρ a).coeff.sum (fun _ b => b) = a)
    (hca : ∀ (a : A) (l : ℤ), ρ ((ρ a).coeff l) = AddMonoidAlgebra.single l ((ρ a).coeff l))
    (S : Set (PrimeSpectrum A)) (hS : IsOpen S)
    (htr : ∀ P ∈ S, ∀ (K : Type u) [Field K] (x : A →+* K), RingHom.ker x = P.asIdeal → ∀ γ : Kˣ,
      ∀ Q : PrimeSpectrum A, Q.asIdeal = RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ) → Q ∈ S)
    (P : PrimeSpectrum A) (hP : P ∈ S) :
    ∃ (f : A) (l : ℤ), ρ f = AddMonoidAlgebra.single l f ∧ f ∉ P.asIdeal ∧
      ∀ Q : PrimeSpectrum A, f ∉ Q.asIdeal → Q ∈ S := by
  classical
  set J := PrimeSpectrum.vanishingIdeal Sᶜ with hJdef
  have hJ : ∀ a ∈ J, ∀ l, (ρ a).coeff l ∈ J := by
    intro a ha l
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro Q hQ
    by_contra hl
    obtain ⟨K, _, x, γ, hker, hne⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_translate_ne_zero ρ Q a l hl
    let Q' : PrimeSpectrum A := ⟨RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ), RingHom.ker_isPrime _⟩
    have hQ' : Q' ∈ S := by
      by_contra h
      exact hne ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ha Q' h)
    exact hQ (htr Q' hQ' K (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate ρ x γ) rfl γ⁻¹ Q (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate_translate_inv ρ hcu hca, hker]))
  have hcl : PrimeSpectrum.zeroLocus (J : Set A) = Sᶜ := by
    rw [hJdef, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hS.isClosed_compl.closure_eq]
  have hPJ : P ∉ PrimeSpectrum.zeroLocus (J : Set A) := by rw [hcl]; exact fun h => h hP
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hPJ
  obtain ⟨a, haJ, haP⟩ := hPJ
  have : ∃ l, (ρ a).coeff l ∉ P.asIdeal := by
    by_contra h
    push Not at h
    apply haP
    rw [← hcu a]
    exact Ideal.sum_mem _ fun l _ => h l
  obtain ⟨l, hl⟩ := this
  refine ⟨(ρ a).coeff l, l, hca a l, hl, fun Q hQ => ?_⟩
  by_contra hQS
  exact hQ ((PrimeSpectrum.mem_vanishingIdeal _ _).mp (hJ a haJ l) Q hQS)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.Translations
