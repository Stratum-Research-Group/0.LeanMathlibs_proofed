import Mathlib

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

theorem finiteAlgebra_submodule_eq_top_of_sup {S M : Type*} [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] (N : Submodule S M)
    (h : N ⊔ maximalIdeal S • (⊤ : Submodule S M) = ⊤) : N = ⊤ := by
  exact top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) h.ge)

theorem finiteDimensional_quotient_of_zeroLocus_subset {k σ : Type*} [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k))
    (h : ∀ z : σ → AlgebraicClosure k, (∀ f ∈ I, MvPolynomial.aeval z f = 0) → z = 0) :
    FiniteDimensional k (MvPolynomial σ k ⧸ I) := by
  have hX : ∀ i, MvPolynomial.X i ∈ I.radical := by
    intro i
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    let _ : Field (MvPolynomial σ k ⧸ J) := Ideal.Quotient.field J
    have : Module.Finite k (MvPolynomial σ k ⧸ J) :=
      finite_of_finite_type_of_isJacobsonRing k (MvPolynomial σ k ⧸ J)
    let φ : (MvPolynomial σ k ⧸ J) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
    have hcomp : φ.comp (Ideal.Quotient.mkₐ k J) =
        MvPolynomial.aeval (fun j => φ (Ideal.Quotient.mk J (MvPolynomial.X j))) :=
      MvPolynomial.algHom_ext fun j => by simp
    have hz : (fun j => φ (Ideal.Quotient.mk J (MvPolynomial.X j))) = 0 := by
      apply h
      intro f hf
      rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hf), map_zero]
    have h0 : φ (Ideal.Quotient.mk J (MvPolynomial.X i)) = 0 := congr_fun hz i
    rw [← map_zero φ] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.toRingHom.injective h0)
  set x : σ → MvPolynomial σ k ⧸ I := fun i => Ideal.Quotient.mk I (MvPolynomial.X i) with hxdef
  have hint : ∀ y ∈ Set.range x, IsIntegral k y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hX i
    refine ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, ?_⟩
    simp [hxdef, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]
  have htop : Algebra.adjoin k (Set.range x) = ⊤ := by
    have : Set.range x = (Ideal.Quotient.mkₐ k I) '' Set.range MvPolynomial.X := by
      rw [← Set.range_comp]; rfl
    rw [this, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k I
  have hfg := fg_adjoin_of_finite (Set.finite_range x) hint
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩

section Complete

variable {E : Type*} [CommRing E]

private theorem finiteAlgebra_finite_maximalSpectrum_aux (V : Type*) [CommRing V] [IsLocalRing V]
    [Algebra V E] [Module.Finite V E] : Finite (MaximalSpectrum E) := by
  have hfin := Algebra.QuasiFinite.finite_primesOver (R := V) (S := E) (maximalIdeal V)
  have := hfin.to_subtype
  refine Finite.of_injective (β := (maximalIdeal V).primesOver E)
    (fun n => ⟨n.asIdeal, n.isMaximal.isPrime, ⟨?_⟩⟩) ?_
  · have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := V) n.asIdeal
    exact (IsLocalRing.eq_maximalIdeal this).symm
  · intro a b hab
    exact MaximalSpectrum.ext (congrArg Subtype.val hab)

theorem finiteAlgebra_finite_maximalSpectrum (V : Type*) [CommRing V] [IsLocalRing V]
    [IsNoetherianRing V] [Algebra V E] [Module.Finite V E] : Finite (MaximalSpectrum E) := by
  exact finiteAlgebra_finite_maximalSpectrum_aux V

private theorem finiteAlgebra_isAdicComplete_module (R M : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete (maximalIdeal R) M := by
  rw [← AdicCompletion.of_bijective_iff]
  refine ⟨AdicCompletion.of_injective _ _, fun y => ?_⟩
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal R) M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r m =>
    obtain ⟨r₀, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R r
    refine ⟨r₀ • m, ?_⟩
    have h : AdicCompletion.of (maximalIdeal R) R r₀ =
        algebraMap R (AdicCompletion (maximalIdeal R) R) r₀ := by
      simp [AdicCompletion.algebraMap_apply]
    rw [AdicCompletion.ofTensorProduct_tmul, h, algebraMap_smul, map_smul]
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨x + z, by rw [map_add, map_add, hx, hz]⟩

private theorem finiteAlgebra_isAdicComplete_map (R B : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing B] [Algebra R B]
    [Module.Finite R B] : IsAdicComplete ((maximalIdeal R).map (algebraMap R B)) B := by
  have := finiteAlgebra_isAdicComplete_module R B
  exact { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr inferInstance,
          toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr inferInstance }

private theorem finiteAlgebra_isArtinianRing_quotient (R B : Type*) [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] :
    IsArtinianRing (B ⧸ (maximalIdeal R).map (algebraMap R B)) := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite R (B ⧸ (maximalIdeal R).map (algebraMap R B)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap
      (Ideal.Quotient.mkₐ_surjective R _)
  have : Module.Finite (R ⧸ maximalIdeal R) (B ⧸ (maximalIdeal R).map (algebraMap R B)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _

private theorem finiteAlgebra_mem_jacobson {B : Type*} [CommRing B] {x : B}
    (h : ∀ m : MaximalSpectrum B, x ∈ m.asIdeal) : x ∈ (⊥ : Ideal B).jacobson := by
  rw [Ideal.jacobson, Submodule.mem_sInf]
  rintro J ⟨-, hJ⟩
  exact h ⟨J, hJ⟩

private theorem finiteAlgebra_mem_of_mem_jacobson {B : Type*} [CommRing B] {x : B}
    (h : x ∈ (⊥ : Ideal B).jacobson) (m : MaximalSpectrum B) : x ∈ m.asIdeal := by
  rw [Ideal.jacobson, Submodule.mem_sInf] at h
  exact h m.asIdeal ⟨bot_le, m.isMaximal⟩

private theorem finiteAlgebra_idempotent_eq_zero {B : Type*} [CommRing B] {e : B}
    (he : IsIdempotentElem e) (hj : e ∈ (⊥ : Ideal B).jacobson) : e = 0 := by
  have hu : IsUnit (1 - e) := by
    have := Ideal.mem_jacobson_bot.mp hj (-1)
    rwa [mul_neg_one, neg_add_eq_sub] at this
  have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  exact hu.mul_left_eq_zero.mp this

private theorem finiteAlgebra_exists_separating [Finite (MaximalSpectrum E)]
    (n : MaximalSpectrum E) :
    ∃ x : E, x - 1 ∈ n.asIdeal ∧ ∀ m : MaximalSpectrum E, m ≠ n → x ∈ m.asIdeal := by
  classical
  have : Fintype (MaximalSpectrum E) := Fintype.ofFinite _
  have hne : ∀ m : MaximalSpectrum E, m ≠ n → ∃ a, a ∈ m.asIdeal ∧ a ∉ n.asIdeal := by
    intro m hm
    by_contra hc
    push Not at hc
    exact hm (MaximalSpectrum.ext (m.isMaximal.eq_of_le n.isMaximal.ne_top hc))
  choose! a ha using hne
  have : n.asIdeal.IsPrime := n.isMaximal.isPrime
  have hx₀n : (∏ m ∈ Finset.univ.erase n, a m) ∉ n.asIdeal := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨m, hm, hmem⟩
    exact (ha m (Finset.ne_of_mem_erase hm)).2 hmem
  obtain ⟨y, i, hi, hyi⟩ := n.isMaximal.exists_inv hx₀n
  refine ⟨y * ∏ m ∈ Finset.univ.erase n, a m, ?_, fun m hm => ?_⟩
  · have : y * ∏ m ∈ Finset.univ.erase n, a m - 1 = -i := by
      rw [← hyi]; ring
    rw [this]
    exact n.asIdeal.neg_mem hi
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    rw [hc]
    exact m.asIdeal.mul_mem_left _ (m.asIdeal.mul_mem_right _ (ha m hm).1)

private theorem finiteAlgebra_exists_idempotent_of (I : Ideal E) [IsAdicComplete I E]
    [IsArtinianRing (E ⧸ I)] [Finite (MaximalSpectrum E)] (n : MaximalSpectrum E) :
    ∃ f : E, IsIdempotentElem f ∧ f ∉ n.asIdeal ∧
      ∀ m : MaximalSpectrum E, m ≠ n → f ∈ m.asIdeal := by
  have : Nontrivial E := ⟨⟨0, 1, fun h => n.isMaximal.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ n.asIdeal.zero_mem))⟩⟩
  obtain ⟨x, hx1, hxm⟩ := finiteAlgebra_exists_separating n
  set J := (⊥ : Ideal E).jacobson with hJdef
  have hIJ : I ≤ J := by simpa only [hJdef, Ideal.jacobson_bot] using (HenselianRing.jac (I := I))
  have hxJ : x * x - x ∈ J := finiteAlgebra_mem_jacobson fun m => by
    by_cases hm : m = n
    · subst hm
      have := m.asIdeal.mul_mem_left x hx1
      rwa [mul_sub, mul_one] at this
    · exact m.asIdeal.sub_mem (m.asIdeal.mul_mem_right x (hxm m hm)) (hxm m hm)
  have hker : ∀ u ∈ RingHom.ker (Ideal.Quotient.factor hIJ), IsNilpotent u := by
    intro u hu
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hu
    have hy : Ideal.Quotient.mk I y ∈ (⊥ : Ideal (E ⧸ I)).jacobson := by
      rw [Ideal.mem_jacobson_bot]
      intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_add]
      exact (Ideal.mem_jacobson_bot.mp hu w).map _
    rw [IsArtinianRing.jacobson_eq_radical] at hy
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, Ideal.mem_bot.mp hk⟩
  obtain ⟨e₁, he₁, he₁x⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.factor hIJ) hker (Ideal.Quotient.mk J x) ⟨Ideal.Quotient.mk I x, rfl⟩ (by
      change Ideal.Quotient.mk J x * Ideal.Quotient.mk J x = Ideal.Quotient.mk J x
      rw [← map_mul, Ideal.Quotient.eq]
      exact hxJ)
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective e₁
  have hP : (Polynomial.X ^ 2 - Polynomial.X : Polynomial E).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
  have hev : (Polynomial.X ^ 2 - Polynomial.X : Polynomial E).eval a₀ ∈ I := by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, pow_two, he₁.eq, sub_self]
  have hder : IsUnit (Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial E).derivative.eval a₀)) := by
    have hd : (Polynomial.X ^ 2 - Polynomial.X : Polynomial E).derivative.eval a₀ =
        2 * a₀ - 1 := by
      simp [one_add_one_eq_two]
    rw [hd]
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (2 * a₀ - 1)) ?_
    have h4 : (2 * a₀ - 1) * (2 * a₀ - 1) = 4 * (a₀ * a₀ - a₀) + 1 := by ring
    rw [← map_mul, h4, map_add, map_mul, map_one, map_sub, map_mul, he₁.eq, sub_self, mul_zero,
      zero_add]
  obtain ⟨e, he, heI⟩ := HenselianRing.is_henselian (I := I) _ hP a₀ hev hder
  have heidem : IsIdempotentElem e := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero, pow_two] at he
    exact he
  have hexJ : e - x ∈ J := by
    have h1 : Ideal.Quotient.mk J a₀ = Ideal.Quotient.mk J x := by
      rw [← he₁x, Ideal.Quotient.factor_mk]
    have h2 : a₀ - x ∈ J := Ideal.Quotient.eq.mp h1
    have := J.add_mem (hIJ heI) h2
    rwa [sub_add_sub_cancel] at this
  refine ⟨e, heidem, fun hen => ?_, fun m hm => ?_⟩
  · apply n.isMaximal.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : E) = e - (e - x) - (x - 1) := by ring
    rw [h1]
    exact n.asIdeal.sub_mem (n.asIdeal.sub_mem hen
      (finiteAlgebra_mem_of_mem_jacobson hexJ n)) hx1
  · have h1 : e = (e - x) + x := by ring
    rw [h1]
    exact m.asIdeal.add_mem (finiteAlgebra_mem_of_mem_jacobson hexJ m) (hxm m hm)

variable {V : Type*} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [Algebra V E]
  [Module.Finite V E]

private theorem finiteAlgebra_exists_idempotent [IsAdicComplete (maximalIdeal V) V]
    (n : MaximalSpectrum E) :
    ∃ f : E, IsIdempotentElem f ∧ f ∉ n.asIdeal ∧
      ∀ m : MaximalSpectrum E, m ≠ n → f ∈ m.asIdeal := by
  have := finiteAlgebra_finite_maximalSpectrum (E := E) V
  have := finiteAlgebra_isAdicComplete_map V E
  have := finiteAlgebra_isArtinianRing_quotient V E
  exact finiteAlgebra_exists_idempotent_of ((maximalIdeal V).map (algebraMap V E)) n

private theorem finiteAlgebra_completeOrthogonalIdempotents {B : Type*} [CommRing B]
    [Fintype (MaximalSpectrum B)] (f : MaximalSpectrum B → B) (hf : ∀ n, IsIdempotentElem (f n))
    (hfn : ∀ n, f n ∉ n.asIdeal) (hfm : ∀ n m, m ≠ n → f n ∈ m.asIdeal) :
    CompleteOrthogonalIdempotents f := by
  classical
  have hortho : OrthogonalIdempotents f := by
    refine ⟨hf, fun n n' hnn' => ?_⟩
    refine finiteAlgebra_idempotent_eq_zero ((hf n).mul (hf n'))
      (finiteAlgebra_mem_jacobson fun m => ?_)
    by_cases hm : m = n
    · subst hm
      exact m.asIdeal.mul_mem_left _ (hfm n' m hnn')
    · exact m.asIdeal.mul_mem_right _ (hfm n m hm)
  refine ⟨hortho, ?_⟩
  have h1 : IsIdempotentElem (1 - ∑ n, f n) :=
    (hortho.isIdempotentElem_sum (s := Finset.univ)).one_sub
  have h2 : 1 - ∑ n, f n = 0 := by
    refine finiteAlgebra_idempotent_eq_zero h1 (finiteAlgebra_mem_jacobson fun m => ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have hm1 : 1 - f m ∈ m.asIdeal := by
      have : f m * (1 - f m) ∈ m.asIdeal := by
        rw [mul_sub, mul_one, (hf m).eq, sub_self]
        exact m.asIdeal.zero_mem
      exact (m.isMaximal.isPrime.mem_or_mem this).resolve_left (hfn m)
    have hrest : ∑ n ∈ Finset.univ.erase m, f n ∈ m.asIdeal :=
      m.asIdeal.sum_mem fun n hn => hfm n m (Finset.ne_of_mem_erase hn).symm
    have : 1 - (f m + ∑ n ∈ Finset.univ.erase m, f n) =
        (1 - f m) - ∑ n ∈ Finset.univ.erase m, f n := by ring
    rw [this]
    exact m.asIdeal.sub_mem hm1 hrest
  exact (sub_eq_zero.mp h2).symm

private theorem finiteAlgebra_isLocalization_quotient {B : Type*} [CommRing B]
    (n : MaximalSpectrum B) (f : B) (hf : IsIdempotentElem f) (hfn : f ∉ n.asIdeal)
    (hfm : ∀ m : MaximalSpectrum B, m ≠ n → f ∈ m.asIdeal) :
    IsLocalization.AtPrime (B ⧸ Ideal.span {1 - f}) n.asIdeal := by
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · have hs' : s ∉ n.asIdeal := hs
    have hspan : Ideal.span {s, 1 - f} = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      have hsm : s ∈ m := hle (Ideal.subset_span (by simp))
      have h1f : 1 - f ∈ m := hle (Ideal.subset_span (by simp))
      have hmn : (⟨m, hm⟩ : MaximalSpectrum B) = n := by
        by_contra hmn
        have hfm' := hfm ⟨m, hm⟩ hmn
        exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.add_mem h1f hfm'))
      exact hs' (by rw [← hmn]; exact hsm)
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hspan
    obtain ⟨c, d, hcd⟩ := hspan
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    rw [Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq]
    have : s * c - 1 = -(d * (1 - f)) := by linear_combination hcd
    rw [this]
    exact (Ideal.span {1 - f}).neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(x, 1), by simp [Ideal.Quotient.algebraMap_eq]⟩
  · rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hxy
    obtain ⟨t, ht⟩ := hxy
    refine ⟨⟨f, hfn⟩, ?_⟩
    have h1 : f * (x - y) = t * (f - f * f) := by rw [← ht]; ring
    rw [hf.eq, sub_self, mul_zero] at h1
    show f * x = f * y
    rw [← sub_eq_zero, ← mul_sub]
    exact h1

theorem finiteAlgebra_bijective_pi_localization [IsAdicComplete (maximalIdeal V) V] :
    Function.Bijective
      (RingHom.pi fun n : MaximalSpectrum E => algebraMap E (Localization.AtPrime n.asIdeal)) := by
  classical
  have := finiteAlgebra_finite_maximalSpectrum (E := E) V
  have : Fintype (MaximalSpectrum E) := Fintype.ofFinite _
  choose f hf using fun n : MaximalSpectrum E => finiteAlgebra_exists_idempotent (V := V) n
  have hcoi : CompleteOrthogonalIdempotents f :=
    finiteAlgebra_completeOrthogonalIdempotents f (fun n => (hf n).1) (fun n => (hf n).2.1)
      (fun n => (hf n).2.2)
  let φ : ∀ n : MaximalSpectrum E,
      (E ⧸ Ideal.span {1 - f n}) ≃ₐ[E] Localization.AtPrime n.asIdeal := fun n => by
    have := finiteAlgebra_isLocalization_quotient n (f n) (hf n).1 (hf n).2.1 (hf n).2.2
    exact IsLocalization.algEquiv n.asIdeal.primeCompl _ _
  let ψ : (∀ n : MaximalSpectrum E, E ⧸ Ideal.span {1 - f n}) ≃+*
      ∀ n : MaximalSpectrum E, Localization.AtPrime n.asIdeal :=
    RingEquiv.piCongrRight fun n => (φ n).toRingEquiv
  have key : (RingHom.pi fun n : MaximalSpectrum E =>
        algebraMap E (Localization.AtPrime n.asIdeal)) =
      ψ.toRingHom.comp
        (RingHom.pi fun n => Ideal.Quotient.mk (Ideal.span {1 - f n})) := by
    refine RingHom.ext fun x => funext fun n => ?_
    change algebraMap E _ x = φ n (Ideal.Quotient.mk _ x)
    rw [← Ideal.Quotient.algebraMap_eq, AlgEquiv.commutes]
  rw [key]
  exact ψ.bijective.comp hcoi.bijective_pi

theorem finiteAlgebra_localization_finite [IsAdicComplete (maximalIdeal V) V]
    (n : MaximalSpectrum E) : Module.Finite V (Localization.AtPrime n.asIdeal) := by
  classical
  have hsurj : Function.Surjective (algebraMap E (Localization.AtPrime n.asIdeal)) := by
    intro z
    obtain ⟨x, hx⟩ := (finiteAlgebra_bijective_pi_localization (V := V) (E := E)).2 (Pi.single n z)
    exact ⟨x, by simpa using congr_fun hx n⟩
  exact Module.Finite.of_surjective
    (IsScalarTower.toAlgHom V E (Localization.AtPrime n.asIdeal)).toLinearMap hsurj

private theorem finiteAlgebra_isPrecomplete_of_le {B : Type*} [CommRing B] {J M : Ideal B}
    (k : ℕ) (hJM : J ≤ M) (hMJ : M ^ k ≤ J) [hJ : IsPrecomplete J B] : IsPrecomplete M B := by
  refine ⟨fun f hf => ?_⟩
  have hle : ∀ m, M ^ ((k + 1) * m) ≤ J ^ m := fun m => by
    rw [pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hMJ) m
  obtain ⟨L, hL⟩ := hJ.prec (f := fun m => f ((k + 1) * m)) (fun {a b} hab =>
    SModEq.mono (Submodule.smul_mono_left (hle a)) (hf (Nat.mul_le_mul_left _ hab)))
  exact ⟨L, fun m => (hf (Nat.le_mul_of_pos_left m k.succ_pos)).trans
    (SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono hJM m)) (hL m))⟩

theorem finiteAlgebra_localization_isAdicComplete [IsAdicComplete (maximalIdeal V) V]
    (n : MaximalSpectrum E) :
    IsAdicComplete (maximalIdeal (Localization.AtPrime n.asIdeal))
      (Localization.AtPrime n.asIdeal) := by
  have hfin : Module.Finite V (Localization.AtPrime n.asIdeal) :=
    finiteAlgebra_localization_finite n
  have : IsNoetherianRing (Localization.AtPrime n.asIdeal) :=
    isNoetherian_of_tower V inferInstance
  have hJc := finiteAlgebra_isAdicComplete_map V (Localization.AtPrime n.asIdeal)
  have hJM : (maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)) ≤
      maximalIdeal (Localization.AtPrime n.asIdeal) := by
    rw [Ideal.map_le_iff_le_comap]
    have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := V)
      (maximalIdeal (Localization.AtPrime n.asIdeal))
    exact (IsLocalRing.eq_maximalIdeal this).ge
  have := finiteAlgebra_isArtinianRing_quotient V (Localization.AtPrime n.asIdeal)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot
    (R := Localization.AtPrime n.asIdeal ⧸
      (maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)))
  have hMJ : maximalIdeal (Localization.AtPrime n.asIdeal) ^ k ≤
      (maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)) := by
    have hmap : (maximalIdeal (Localization.AtPrime n.asIdeal)).map (Ideal.Quotient.mk
        ((maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)))) ≤
        (⊥ : Ideal (Localization.AtPrime n.asIdeal ⧸
          (maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)))).jacobson := by
      rw [Ideal.map_le_iff_le_comap]
      intro u hu
      rw [Ideal.mem_comap, Ideal.mem_jacobson_bot]
      intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), ← map_add]
      refine IsUnit.map _ ?_
      by_contra hnu
      have h1 : u * w + 1 ∈ maximalIdeal (Localization.AtPrime n.asIdeal) :=
        (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
      have h2 : u * w ∈ maximalIdeal (Localization.AtPrime n.asIdeal) :=
        Ideal.mul_mem_right _ _ hu
      have h3 : (1 : Localization.AtPrime n.asIdeal) ∈
          maximalIdeal (Localization.AtPrime n.asIdeal) := by
        simpa using Ideal.sub_mem _ h1 h2
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
    have h0 : ((maximalIdeal (Localization.AtPrime n.asIdeal)) ^ k).map (Ideal.Quotient.mk
        ((maximalIdeal V).map (algebraMap V (Localization.AtPrime n.asIdeal)))) = ⊥ := by
      rw [Ideal.map_pow, ← le_bot_iff, ← Ideal.zero_eq_bot, ← hk]
      exact Ideal.pow_right_mono hmap k
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h0
  have hpre : IsPrecomplete (maximalIdeal (Localization.AtPrime n.asIdeal))
      (Localization.AtPrime n.asIdeal) := finiteAlgebra_isPrecomplete_of_le k hJM hMJ
  exact { toIsHausdorff := inferInstance, toIsPrecomplete := hpre }

end Complete

section Generic

private theorem finiteAlgebra_factor_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq]
  have hc := c.property h
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hc
  have := (I ^ m).neg_mem hc
  rwa [neg_sub] at this

private theorem finiteAlgebra_isAdicComplete_of_equiv {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    [IsAdicComplete I N] : IsAdicComplete I M := by
  have hmap : ∀ (f : M ≃ₗ[R] N) (k : ℕ) {x y : M}, x ≡ y [SMOD (I ^ k • ⊤ : Submodule R M)] →
      f x ≡ f y [SMOD (I ^ k • ⊤ : Submodule R N)] := by
    intro f k x y hxy
    have := hxy.map f.toLinearMap
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective] at this
    exact this
  have hmap' : ∀ (k : ℕ) {x y : N}, x ≡ y [SMOD (I ^ k • ⊤ : Submodule R N)] →
      e.symm x ≡ e.symm y [SMOD (I ^ k • ⊤ : Submodule R M)] := by
    intro k x y hxy
    have := hxy.map e.symm.toLinearMap
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
      at this
    exact this
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · have : e x = 0 := IsHausdorff.haus inferInstance (e x) fun k => by
      simpa using hmap e k (hx k)
    simpa using congrArg e.symm this
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance (f := fun k => e (f k))
      (fun hmn => hmap e _ (hf hmn))
    refine ⟨e.symm L, fun k => ?_⟩
    simpa using hmap' k (hL k)

private theorem finiteAlgebra_ofTensorProduct_bijective {R M : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Function.Bijective (AdicCompletion.ofTensorProduct I M) := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M
  let e : ((Fin k → R) ⧸ LinearMap.ker p) ≃ₗ[R] M := p.quotKerEquivOfSurjective hp
  have hQ := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I
    ((Fin k → R) ⧸ LinearMap.ker p)
  have hnat := congrArg DFunLike.coe (AdicCompletion.ofTensorProduct_naturality I e.toLinearMap)
  have h1 : Function.Bijective (AdicCompletion.map I e.toLinearMap) := by
    have : ⇑(AdicCompletion.map I e.toLinearMap) = ⇑(AdicCompletion.congr I e) :=
      funext fun x => (AdicCompletion.congr_apply I e x).symm
    rw [this]
    exact (AdicCompletion.congr I e).bijective
  have h2 : Function.Bijective (TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : AdicCompletion I R →ₗ[AdicCompletion I R] AdicCompletion I R)
      e.toLinearMap) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (AdicCompletion I R)
      (AdicCompletion I R)) e).bijective
  have h3 : Function.Bijective (⇑(AdicCompletion.ofTensorProduct I M) ∘
      ⇑(TensorProduct.AlgebraTensorModule.map
        (LinearMap.id : AdicCompletion I R →ₗ[AdicCompletion I R] AdicCompletion I R)
        e.toLinearMap)) := by
    rw [← LinearMap.coe_comp, ← hnat, LinearMap.coe_comp]
    exact h1.comp hQ
  exact (Function.Bijective.of_comp_iff _ h2).mp h3

private theorem finiteAlgebra_isAdicComplete_of_surjective {R S : Type*} [CommRing R]
    [CommRing S] (I : Ideal R) [IsAdicComplete I R] (π : R →+* S) (hπ : Function.Surjective π)
    (f : R) (hf : IsIdempotentElem f) (hker : RingHom.ker π = Ideal.span {1 - f}) :
    IsAdicComplete (I.map π) S := by
  have hpow : ∀ (k : ℕ) (x : R), π x ∈ (I.map π) ^ k → f * x ∈ I ^ k := by
    intro k x hx
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective π hπ] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hxy : y - x ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, hyx, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at hxy
    obtain ⟨t, ht⟩ := hxy
    have h1 : f * (y - x) = t * (f - f * f) := by rw [← ht]; ring
    rw [hf.eq, sub_self, mul_zero, mul_sub, sub_eq_zero] at h1
    rw [← h1]
    exact Ideal.mul_mem_left _ _ hy
  have hfx : ∀ x : R, π (f * x) = π x := by
    intro x
    have : x - f * x ∈ RingHom.ker π := by
      rw [hker, Ideal.mem_span_singleton']
      exact ⟨x, by ring⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this.symm
  have hsm : ∀ (U : Ideal S) {a b : S}, a ≡ b [SMOD (U • ⊤ : Submodule S S)] ↔ a - b ∈ U := by
    intro U a b
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hsmR : ∀ (U : Ideal R) {a b : R}, a ≡ b [SMOD (U • ⊤ : Submodule R R)] ↔ a - b ∈ U := by
    intro U a b
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  refine { toIsHausdorff := ⟨fun b hb => ?_⟩, toIsPrecomplete := ⟨fun g hg => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hπ b
    have h0 : f * x = 0 := IsHausdorff.haus inferInstance (f * x) fun k => by
      rw [hsmR, sub_zero]
      have := (hsm _).mp (hb k)
      rw [sub_zero] at this
      exact hpow k x this
    rw [← hfx, h0, map_zero]
  · choose x hx using fun k => hπ (g k)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance (f := fun k => f * x k) (fun {a c} hac => by
      rw [hsmR, ← mul_sub]
      have := (hsm _).mp (hg hac)
      rw [← hx a, ← hx c, ← map_sub] at this
      exact hpow a _ this)
    refine ⟨π L, fun k => ?_⟩
    rw [hsm, ← hx k, ← hfx, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem π (by simpa using (hsmR _).mp (hL k))

private theorem finiteAlgebra_isAdicComplete_of_le {B : Type*} [CommRing B] {J M : Ideal B}
    (k : ℕ) (hJM : J ≤ M) (hMJ : M ^ k ≤ J) [hJ : IsAdicComplete J B] : IsAdicComplete M B := by
  have hle : ∀ m, M ^ ((k + 1) * m) ≤ J ^ m := fun m => by
    rw [pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hMJ) m
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · exact IsHausdorff.haus inferInstance x fun m =>
      SModEq.mono (Submodule.smul_mono_left (hle m)) (hx ((k + 1) * m))
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance (I := J) (f := fun m => f ((k + 1) * m))
      (fun {a b} hab =>
        SModEq.mono (Submodule.smul_mono_left (hle a)) (hf (Nat.mul_le_mul_left _ hab)))
    exact ⟨L, fun m => (hf (Nat.le_mul_of_pos_left m k.succ_pos)).trans
      (SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono hJM m)) (hL m))⟩

private theorem finiteAlgebra_exists_pow_le {B : Type*} [CommRing B] [IsLocalRing B]
    (J : Ideal B) [IsArtinianRing (B ⧸ J)] : ∃ k, maximalIdeal B ^ k ≤ J := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B ⧸ J)
  refine ⟨k, ?_⟩
  have hmap : (maximalIdeal B).map (Ideal.Quotient.mk J) ≤ (⊥ : Ideal (B ⧸ J)).jacobson := by
    rw [Ideal.map_le_iff_le_comap]
    intro u hu
    rw [Ideal.mem_comap, Ideal.mem_jacobson_bot]
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), ← map_add]
    refine IsUnit.map _ ?_
    by_contra hnu
    have h1 : u * w + 1 ∈ maximalIdeal B :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have h2 : u * w ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hu
    have h3 : (1 : B) ∈ maximalIdeal B := by simpa using Ideal.sub_mem _ h1 h2
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  have h0 : ((maximalIdeal B) ^ k).map (Ideal.Quotient.mk J) = ⊥ := by
    rw [Ideal.map_pow, ← le_bot_iff, ← Ideal.zero_eq_bot, ← hk]
    exact Ideal.pow_right_mono hmap k
  rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h0

private theorem finiteAlgebra_bijective_to_adicCompletion {A B : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (α : A →+* B)
    (ψ : B →+* AdicCompletion (maximalIdeal A) A)
    (h1 : ∀ a, ψ (α a) = AdicCompletion.of _ _ a)
    (h2 : ∀ (j : ℕ) (b : B), ∃ a, b - α a ∈ maximalIdeal B ^ j)
    (h3 : ∀ b ∈ maximalIdeal B, ψ b ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A))
    (h4 : ∀ a ∈ maximalIdeal A, α a ∈ maximalIdeal B) : Function.Bijective ψ := by
  have hkill : ∀ (j : ℕ) (b : B), b ∈ maximalIdeal B ^ j →
      AdicCompletion.evalₐ (maximalIdeal A) j (ψ b) = 0 := by
    intro j b hb
    have hle : (maximalIdeal B) ^ j ≤ ((maximalIdeal A ^ j).map
        (algebraMap A (AdicCompletion (maximalIdeal A) A))).comap ψ := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_pow]
      refine Ideal.pow_right_mono ?_ j
      rw [← AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap]
      exact h3
    have hψ := hle hb
    rw [Ideal.mem_comap] at hψ
    have hker : (maximalIdeal A ^ j).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ≤
        RingHom.ker (AdicCompletion.evalₐ (maximalIdeal A) j) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, AdicCompletion.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of,
        Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    exact hker hψ
  have hα : ∀ (j : ℕ) (a : A), a ∈ maximalIdeal A ^ j → α a ∈ maximalIdeal B ^ j := by
    intro j a ha
    have : (maximalIdeal A ^ j).map α ≤ maximalIdeal B ^ j := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h4) j
    exact this (Ideal.mem_map_of_mem α ha)
  have hev : ∀ (j : ℕ) (a : A), AdicCompletion.evalₐ (maximalIdeal A) j (ψ (α a)) =
      Ideal.Quotient.mk _ a := by
    intro j a
    rw [h1, AdicCompletion.evalₐ_of]
  have hmem : ∀ (j : ℕ) (b : B), AdicCompletion.evalₐ (maximalIdeal A) j (ψ b) = 0 →
      b ∈ maximalIdeal B ^ j := by
    intro j b hb
    obtain ⟨a, ha⟩ := h2 j b
    have h0 : Ideal.Quotient.mk (maximalIdeal A ^ j) a = 0 := by
      have h := hkill j _ ha
      rw [map_sub, map_sub, hb, hev, zero_sub, neg_eq_zero] at h
      exact h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have := Ideal.add_mem _ ha (hα j a h0)
    rwa [sub_add_cancel] at this
  have hsm : ∀ (U : Ideal B) {x y : B}, x ≡ y [SMOD (U • ⊤ : Submodule B B)] ↔ x - y ∈ U := by
    intro U x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  refine ⟨(injective_iff_map_eq_zero ψ).mpr fun b hb => ?_, fun y => ?_⟩
  · refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal B) B) b fun j => ?_
    rw [hsm, sub_zero]
    exact hmem j b (by rw [hb, map_zero])
  · choose a ha using fun j =>
      Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) j y)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance (I := maximalIdeal B)
      (f := fun j => α (a j)) (fun {j k} hjk => by
        rw [hsm, ← map_sub]
        apply hα
        rw [← Ideal.Quotient.eq, ha j, ← finiteAlgebra_factor_evalₐ _ hjk, ← ha k,
          Ideal.Quotient.factor_mk])
    refine ⟨L, AdicCompletion.ext_evalₐ fun j => ?_⟩
    have h := hkill j _ ((hsm _).mp (hL j))
    rw [map_sub, map_sub, hev, ha j, sub_eq_zero] at h
    exact h.symm

private theorem finiteAlgebra_localization_isAdicComplete_of {E : Type*} [CommRing E]
    (J : Ideal E) [IsAdicComplete J E] [IsArtinianRing (E ⧸ J)] [Finite (MaximalSpectrum E)]
    (n : MaximalSpectrum E) :
    IsAdicComplete (maximalIdeal (Localization.AtPrime n.asIdeal))
      (Localization.AtPrime n.asIdeal) := by
  obtain ⟨f, hf, hfn, hfm⟩ := finiteAlgebra_exists_idempotent_of J n
  have hloc := finiteAlgebra_isLocalization_quotient n f hf hfn hfm
  let φ := IsLocalization.algEquiv n.asIdeal.primeCompl (E ⧸ Ideal.span {1 - f})
    (Localization.AtPrime n.asIdeal)
  have hπ : ∀ x, algebraMap E (Localization.AtPrime n.asIdeal) x =
      φ (Ideal.Quotient.mk _ x) := fun x => by
    rw [← Ideal.Quotient.algebraMap_eq, AlgEquiv.commutes]
  have hsurj : Function.Surjective (algebraMap E (Localization.AtPrime n.asIdeal)) := by
    intro b
    obtain ⟨z, rfl⟩ := φ.surjective b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, hπ x⟩
  have hker : RingHom.ker (algebraMap E (Localization.AtPrime n.asIdeal)) =
      Ideal.span {1 - f} := by
    ext x
    rw [RingHom.mem_ker, hπ, map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hJB := finiteAlgebra_isAdicComplete_of_surjective J _ hsurj f hf hker
  have hJn : J ≤ n.asIdeal := fun x hx =>
    finiteAlgebra_mem_of_mem_jacobson (by simpa only [Ideal.jacobson_bot] using HenselianRing.jac (I := J) hx) n
  have hle : J.map (algebraMap E (Localization.AtPrime n.asIdeal)) ≤
      maximalIdeal (Localization.AtPrime n.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hJn
  have : IsArtinianRing (Localization.AtPrime n.asIdeal ⧸
      J.map (algebraMap E (Localization.AtPrime n.asIdeal))) :=
    (Ideal.quotientMap_surjective (H := Ideal.le_comap_map) hsurj).isArtinianRing
  obtain ⟨k, hk⟩ := finiteAlgebra_exists_pow_le
    (J.map (algebraMap E (Localization.AtPrime n.asIdeal)))
  exact finiteAlgebra_isAdicComplete_of_le k hle hk

section Completion

variable {V₀ : Type*} [CommRing V₀] [IsLocalRing V₀] [IsNoetherianRing V₀] {E₀ : Type*}
  [CommRing E₀] [Algebra V₀ E₀] [Module.Finite V₀ E₀]

private theorem finiteAlgebra_tensor_localization_isAdicComplete
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) :
    IsAdicComplete (maximalIdeal (Localization.AtPrime n.asIdeal))
      (Localization.AtPrime n.asIdeal) := by
  have hbij := finiteAlgebra_ofTensorProduct_bijective (R := V₀) (M := E₀) (maximalIdeal V₀)
  have : IsAdicComplete (maximalIdeal V₀) (AdicCompletion (maximalIdeal V₀) E₀) :=
    AdicCompletion.isAdicComplete (M := E₀) (maximalIdeal V₀).fg_of_isNoetherianRing
  have hE : IsAdicComplete (maximalIdeal V₀) (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) :=
    finiteAlgebra_isAdicComplete_of_equiv (maximalIdeal V₀)
      ((LinearEquiv.ofBijective _ hbij).restrictScalars V₀)
  have hJ : IsAdicComplete ((maximalIdeal V₀).map
      (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)))
      (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) :=
    { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr inferInstance,
      toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr inferInstance }
  have hJeq : (maximalIdeal (AdicCompletion (maximalIdeal V₀) V₀)).map
      (algebraMap (AdicCompletion (maximalIdeal V₀) V₀)
        (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) =
      (maximalIdeal V₀).map (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) := by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hart : IsArtinianRing ((AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) ⧸
      (maximalIdeal V₀).map (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) := by
    rw [← hJeq]
    exact finiteAlgebra_isArtinianRing_quotient _ _
  have hfin : Finite (MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) :=
    finiteAlgebra_finite_maximalSpectrum_aux (AdicCompletion (maximalIdeal V₀) V₀)
  exact finiteAlgebra_localization_isAdicComplete_of
    ((maximalIdeal V₀).map (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) n

variable {V₀ : Type*} [CommRing V₀] [IsLocalRing V₀] [IsNoetherianRing V₀] {E₀ : Type*}
  [CommRing E₀] [Algebra V₀ E₀] [Module.Finite V₀ E₀]

private theorem finiteAlgebra_sub_mem_pow_smul_top (j : ℕ) (v : AdicCompletion (maximalIdeal V₀) V₀)
    (v₀ : V₀) (h : AdicCompletion.evalₐ (maximalIdeal V₀) j v = Ideal.Quotient.mk _ v₀) :
    v - algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀) v₀ ∈
      (maximalIdeal V₀ ^ j • ⊤ : Submodule V₀ (AdicCompletion (maximalIdeal V₀) V₀)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal V₀).fg_of_isNoetherianRing,
    LinearMap.mem_ker]
  have he : AdicCompletion.evalₐ (maximalIdeal V₀) j
      (v - algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀) v₀) = 0 := by
    rw [map_sub, h, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, sub_self]
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _))] at he
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (maximalIdeal V₀) V₀ j
    (v - algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀) v₀))
  rw [← hw] at he ⊢
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simpa [smul_eq_mul, Ideal.mul_top] using he

private theorem finiteAlgebra_tensor_exists_sub_mem (j : ℕ)
    (x : AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) :
    ∃ e₀ : E₀, x - (Algebra.TensorProduct.includeRight :
        E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) e₀ ∈
      ((maximalIdeal V₀).map
        (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) ^ j := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul v e =>
    obtain ⟨v₀, hv₀⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (maximalIdeal V₀) j v)
    have ht := finiteAlgebra_sub_mem_pow_smul_top j v v₀ hv₀.symm
    refine ⟨v₀ • e, ?_⟩
    have heq : v ⊗ₜ[V₀] e - (Algebra.TensorProduct.includeRight :
        E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) (v₀ • e) =
        (TensorProduct.mk V₀ (AdicCompletion (maximalIdeal V₀) V₀) E₀).flip e
          (v - algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀) v₀) := by
      rw [Algebra.TensorProduct.includeRight_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.sub_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [heq, ← Ideal.map_pow, ← Submodule.restrictScalars_mem V₀, ← Ideal.smul_top_eq_map]
    have hmap := Submodule.mem_map_of_mem
      (f := (TensorProduct.mk V₀ (AdicCompletion (maximalIdeal V₀) V₀) E₀).flip e) ht
    rw [Submodule.map_smul''] at hmap
    exact Submodule.smul_mono le_rfl le_top hmap
  | add a b ha hb =>
    obtain ⟨e₁, h₁⟩ := ha
    obtain ⟨e₂, h₂⟩ := hb
    refine ⟨e₁ + e₂, ?_⟩
    have heq : a + b - (Algebra.TensorProduct.includeRight :
        E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) (e₁ + e₂) =
        (a - (Algebra.TensorProduct.includeRight :
          E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) e₁) +
        (b - (Algebra.TensorProduct.includeRight :
          E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) e₂) := by
      rw [map_add]; abel
    rw [heq]
    exact Ideal.add_mem _ h₁ h₂

private theorem finiteAlgebra_tensor_map_le
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) :
    (maximalIdeal V₀).map (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) ≤
      n.asIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro v hv
  rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply V₀ (AdicCompletion (maximalIdeal V₀) V₀)
    (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)]
  have h1 : algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀) v ∈
      maximalIdeal (AdicCompletion (maximalIdeal V₀) V₀) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ hv
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal
    (R := AdicCompletion (maximalIdeal V₀) V₀) n.asIdeal
  rw [← IsLocalRing.eq_maximalIdeal hmax] at h1
  exact h1

end Completion

private theorem finiteAlgebra_quotientMap_evalₐ_compat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (K : Ideal S) (h : ∀ j, I ^ j ≤ (K ^ j).comap (Algebra.ofId R S))
    {j k : ℕ} (hjk : j ≤ k) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hjk)).comp
        ((Ideal.quotientMapₐ _ (Algebra.ofId R S) (h k)).comp (AdicCompletion.evalₐ I k)) =
      (Ideal.quotientMapₐ _ (Algebra.ofId R S) (h j)).comp (AdicCompletion.evalₐ I j) := by
  refine AlgHom.ext fun v => ?_
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k v)
  have hj : AdicCompletion.evalₐ I j v = Ideal.Quotient.mk _ w := by
    rw [← finiteAlgebra_factor_evalₐ I hjk, ← hw, Ideal.Quotient.factor_mk]
  simp only [AlgHom.comp_apply, hj]
  rw [← hw]
  rfl

end Generic

section Completion

variable {V₀ : Type*} [CommRing V₀] [IsLocalRing V₀] [IsNoetherianRing V₀] {E₀ : Type*}
  [CommRing E₀] [Algebra V₀ E₀] [Module.Finite V₀ E₀]

private theorem finiteAlgebra_tensor_algebraMap_mem
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))
    (n₀ : Ideal E₀) [n₀.IsPrime]
    (hn₀ : ∀ e₀ : E₀, e₀ ∈ n₀ ↔
      (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀ ∈ n.asIdeal)
    (v : V₀) (hv : v ∈ maximalIdeal V₀) :
    algebraMap V₀ (Localization.AtPrime n₀) v ∈ maximalIdeal (Localization.AtPrime n₀) := by
  rw [IsScalarTower.algebraMap_apply V₀ E₀ (Localization.AtPrime n₀),
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ n₀, hn₀]
  have h : (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] (algebraMap V₀ E₀ v) =
      algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) v :=
    (Algebra.TensorProduct.includeRight :
      E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).commutes v
  rw [h]
  exact finiteAlgebra_tensor_map_le n (Ideal.mem_map_of_mem _ hv)

private theorem finiteAlgebra_tensor_exists_hom
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))
    (n₀ : Ideal E₀) [n₀.IsPrime]
    (hn₀ : ∀ e₀ : E₀, e₀ ∈ n₀ ↔
      (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀ ∈ n.asIdeal) :
    ∃ P : AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀ →+*
        AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀),
      (∀ e₀ : E₀, P ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀) =
        algebraMap (Localization.AtPrime n₀) _ (algebraMap E₀ (Localization.AtPrime n₀) e₀)) ∧
      ∀ v ∈ maximalIdeal V₀, AdicCompletion.evalOneₐ (maximalIdeal (Localization.AtPrime n₀))
        (P (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) v)) = 0 := by
  have hm₀ := finiteAlgebra_tensor_algebraMap_mem n n₀ hn₀
  have hpow : ∀ j, maximalIdeal V₀ ^ j ≤ (maximalIdeal (Localization.AtPrime n₀) ^ j).comap
      (Algebra.ofId V₀ (Localization.AtPrime n₀)) := by
    intro j
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ j
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, Algebra.ofId_apply]
    exact hm₀ v hv
  let ν := AdicCompletion.liftAlgHom (maximalIdeal (Localization.AtPrime n₀))
    (fun j => (Ideal.quotientMapₐ _ (Algebra.ofId V₀ (Localization.AtPrime n₀)) (hpow j)).comp
      (AdicCompletion.evalₐ (maximalIdeal V₀) j))
    (fun hjk => finiteAlgebra_quotientMap_evalₐ_compat _ _ hpow hjk)
  have htower : IsScalarTower V₀ (Localization.AtPrime n₀)
      (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)) :=
    IsScalarTower.of_algebraMap_eq fun v => by
      simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  let g : E₀ →ₐ[V₀]
      AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀) :=
    (IsScalarTower.toAlgHom V₀ (Localization.AtPrime n₀) _).comp
      (IsScalarTower.toAlgHom V₀ E₀ (Localization.AtPrime n₀))
  refine ⟨(Algebra.TensorProduct.productMap ν g).toRingHom, fun e₀ => ?_, fun v hv => ?_⟩
  · change Algebra.TensorProduct.productMap ν g
      ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  · change AdicCompletion.evalOneₐ _ (Algebra.TensorProduct.productMap ν g
      (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) v)) = 0
    rw [AlgHom.commutes, AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hm₀ v hv)

private theorem finiteAlgebra_tensor_exists_lift
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))
    (n₀ : Ideal E₀) [n₀.IsPrime]
    (hn₀ : ∀ e₀ : E₀, e₀ ∈ n₀ ↔
      (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀ ∈ n.asIdeal)
    [IsNoetherianRing (Localization.AtPrime n₀)] :
    ∃ ψ : Localization.AtPrime n.asIdeal →+*
        AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀),
      (∀ e₀ : E₀, ψ (algebraMap _ (Localization.AtPrime n.asIdeal)
          ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀)) =
        algebraMap (Localization.AtPrime n₀) _ (algebraMap E₀ (Localization.AtPrime n₀) e₀)) ∧
      ∀ b ∈ maximalIdeal (Localization.AtPrime n.asIdeal), ψ b ∈ maximalIdeal
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)) := by
  obtain ⟨P, hPι, hPv⟩ := finiteAlgebra_tensor_exists_hom n n₀ hn₀
  have hmaxA : ∀ y : AdicCompletion (maximalIdeal (Localization.AtPrime n₀))
      (Localization.AtPrime n₀), y ∈ maximalIdeal (AdicCompletion
        (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)) ↔
      AdicCompletion.evalOneₐ (maximalIdeal (Localization.AtPrime n₀)) y = 0 := by
    intro y
    rw [AdicCompletion.maximalIdeal_eq_map, ← AdicCompletion.ker_evalOneₐ_eq_map _
      (maximalIdeal (Localization.AtPrime n₀)).fg_of_isNoetherianRing, RingHom.mem_ker]
    rfl
  have hJP : ∀ y ∈ (maximalIdeal V₀).map
      (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)),
      AdicCompletion.evalOneₐ (maximalIdeal (Localization.AtPrime n₀)) (P y) = 0 := by
    intro y hy
    have hle : (maximalIdeal V₀).map
        (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) ≤
        RingHom.ker ((AdicCompletion.evalOneₐ
          (maximalIdeal (Localization.AtPrime n₀))).toRingHom.comp P) := by
      rw [Ideal.map_le_iff_le_comap]
      intro v hv
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact hPv v hv
    exact hle hy
  have hevP : ∀ x ∈ n.asIdeal,
      AdicCompletion.evalOneₐ (maximalIdeal (Localization.AtPrime n₀)) (P x) = 0 := by
    intro x hx
    obtain ⟨x₀, hx₀⟩ := finiteAlgebra_tensor_exists_sub_mem 1 x
    rw [pow_one, Algebra.TensorProduct.includeRight_apply] at hx₀
    have hx₀n : (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] x₀ ∈ n.asIdeal := by
      have := n.asIdeal.sub_mem hx (finiteAlgebra_tensor_map_le n hx₀)
      rwa [sub_sub_cancel] at this
    have hsplit : x = (x - (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] x₀) +
        (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] x₀ := by ring
    rw [hsplit, map_add, map_add, hJP _ hx₀, zero_add, hPι, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalOneₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ n₀ x₀).mpr ((hn₀ x₀).mpr hx₀n))
  have hker : RingHom.ker ((AdicCompletion.evalOneₐ
      (maximalIdeal (Localization.AtPrime n₀))).toRingHom.comp P) = n.asIdeal :=
    (n.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun x hx => RingHom.mem_ker.mpr (hevP x hx)).symm
  have hunit : ∀ s : n.asIdeal.primeCompl, IsUnit (P s) := by
    intro s
    by_contra hs
    have h1 : P s ∈ maximalIdeal (AdicCompletion
        (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)) :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hs)
    rw [hmaxA] at h1
    have h2 : (s : AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀) ∈ RingHom.ker
        ((AdicCompletion.evalOneₐ (maximalIdeal (Localization.AtPrime n₀))).toRingHom.comp P) :=
      RingHom.mem_ker.mpr h1
    rw [hker] at h2
    exact s.2 h2
  refine ⟨IsLocalization.lift hunit, fun e₀ => ?_, fun b hb => ?_⟩
  · rw [IsLocalization.lift_eq, hPι]
  · rw [← Localization.AtPrime.map_eq_maximalIdeal] at hb
    have hle : Ideal.map (algebraMap _ (Localization.AtPrime n.asIdeal)) n.asIdeal ≤
        (maximalIdeal (AdicCompletion (maximalIdeal (Localization.AtPrime n₀))
          (Localization.AtPrime n₀))).comap (IsLocalization.lift hunit) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, IsLocalization.lift_eq, hmaxA]
      exact hevP x hx
    exact hle hb

private theorem finiteAlgebra_tensor_exists_sub_mem_pow
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))
    (n₀ : Ideal E₀) [n₀.IsPrime]
    (hn₀ : ∀ e₀ : E₀, e₀ ∈ n₀ ↔
      (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀ ∈ n.asIdeal)
    (α : Localization.AtPrime n₀ →+* Localization.AtPrime n.asIdeal)
    (hα : ∀ e₀ : E₀, α (algebraMap E₀ _ e₀) = algebraMap _ (Localization.AtPrime n.asIdeal)
      ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀))
    (j : ℕ) (b : Localization.AtPrime n.asIdeal) :
    ∃ a, b - α a ∈ maximalIdeal (Localization.AtPrime n.asIdeal) ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, by simp⟩
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective n.asIdeal.primeCompl b
  obtain ⟨x₀, hx₀⟩ := finiteAlgebra_tensor_exists_sub_mem j x
  obtain ⟨s₀, hs₀⟩ := finiteAlgebra_tensor_exists_sub_mem j
    (s : AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)
  rw [Algebra.TensorProduct.includeRight_apply] at hx₀ hs₀
  have hJj := (Ideal.pow_le_self hj.ne').trans (finiteAlgebra_tensor_map_le (E₀ := E₀) n)
  have hs₀n : (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] s₀ ∉ n.asIdeal := by
    intro hs
    apply s.2
    have := n.asIdeal.add_mem (hJj hs₀) hs
    rwa [sub_add_cancel] at this
  have hs₀n' : s₀ ∈ n₀.primeCompl := fun h => hs₀n ((hn₀ s₀).mp h)
  refine ⟨IsLocalization.mk' (Localization.AtPrime n₀) x₀ ⟨s₀, hs₀n'⟩, ?_⟩
  have hmapJ : ∀ y ∈ ((maximalIdeal V₀).map
      (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) ^ j,
      algebraMap _ (Localization.AtPrime n.asIdeal) y ∈
        maximalIdeal (Localization.AtPrime n.asIdeal) ^ j := by
    intro y hy
    have hle : (((maximalIdeal V₀).map
        (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) ^ j).map
        (algebraMap _ (Localization.AtPrime n.asIdeal)) ≤
        maximalIdeal (Localization.AtPrime n.asIdeal) ^ j := by
      rw [Ideal.map_pow, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.pow_right_mono (Ideal.map_mono (finiteAlgebra_tensor_map_le n)) j
    exact hle (Ideal.mem_map_of_mem _ hy)
  set π := algebraMap (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)
    (Localization.AtPrime n.asIdeal) with hπ
  set t := (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] s₀ with ht
  set u := (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] x₀ with hu
  have hunit : IsUnit (π s * π t) :=
    (IsLocalization.map_units _ s).mul (IsLocalization.map_units (M := n.asIdeal.primeCompl)
      (Localization.AtPrime n.asIdeal) ⟨t, hs₀n⟩)
  have e1 : IsLocalization.mk' (Localization.AtPrime n.asIdeal) x s * π s = π x :=
    IsLocalization.mk'_spec _ x s
  have e2 : α (IsLocalization.mk' (Localization.AtPrime n₀) x₀ ⟨s₀, hs₀n'⟩) * π t = π u := by
    have := congrArg α (IsLocalization.mk'_spec (Localization.AtPrime n₀) x₀ ⟨s₀, hs₀n'⟩)
    rw [map_mul, hα, hα] at this
    exact this
  have hnum : x * t - u * s ∈ ((maximalIdeal V₀).map
      (algebraMap V₀ (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))) ^ j := by
    have : x * t - u * s = (x - u) * t - u * (s - t) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hx₀) (Ideal.mul_mem_left _ _ hs₀)
  have hprod : (IsLocalization.mk' (Localization.AtPrime n.asIdeal) x s -
      α (IsLocalization.mk' (Localization.AtPrime n₀) x₀ ⟨s₀, hs₀n'⟩)) * (π s * π t) =
      π (x * t - u * s) := by
    rw [map_sub, map_mul, map_mul]
    linear_combination (π t) * e1 - (π s) * e2
  have hm : (IsLocalization.mk' (Localization.AtPrime n.asIdeal) x s -
      α (IsLocalization.mk' (Localization.AtPrime n₀) x₀ ⟨s₀, hs₀n'⟩)) * (π s * π t) ∈
      maximalIdeal (Localization.AtPrime n.asIdeal) ^ j := by
    rw [hprod]
    exact hmapJ _ hnum
  have hfin := Ideal.mul_mem_right
    ((hunit.unit⁻¹ : (Localization.AtPrime n.asIdeal)ˣ) : Localization.AtPrime n.asIdeal)
    (maximalIdeal (Localization.AtPrime n.asIdeal) ^ j) hm
  rwa [mul_assoc, hunit.mul_val_inv, mul_one] at hfin

end Completion

private theorem finiteAlgebra_tensor_exists_equiv {V₀ : Type*} [CommRing V₀] [IsLocalRing V₀]
    [IsNoetherianRing V₀] {E₀ : Type*} [CommRing E₀] [Algebra V₀ E₀] [Module.Finite V₀ E₀]
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀))
    (n₀ : Ideal E₀) [n₀.IsPrime]
    (hn₀ : ∀ e₀ : E₀, e₀ ∈ n₀ ↔
      (1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀ ∈ n.asIdeal)
    [IsNoetherianRing (Localization.AtPrime n₀)]
    (α : Localization.AtPrime n₀ →+* Localization.AtPrime n.asIdeal)
    (hα : ∀ e₀ : E₀, α (algebraMap E₀ _ e₀) = algebraMap _ (Localization.AtPrime n.asIdeal)
      ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀))
    (h4 : ∀ a ∈ maximalIdeal (Localization.AtPrime n₀),
      α a ∈ maximalIdeal (Localization.AtPrime n.asIdeal)) :
    ∃ φ : Localization.AtPrime n.asIdeal ≃+*
        AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀),
      ∀ e₀ : E₀, φ (algebraMap _ (Localization.AtPrime n.asIdeal)
          ((1 : AdicCompletion (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀)) =
        AdicCompletion.of _ _ (algebraMap E₀ _ e₀) := by
  have : IsAdicComplete (maximalIdeal (Localization.AtPrime n.asIdeal))
      (Localization.AtPrime n.asIdeal) := finiteAlgebra_tensor_localization_isAdicComplete n
  obtain ⟨ψ, hψ, h3⟩ := finiteAlgebra_tensor_exists_lift n n₀ hn₀
  have h1 : ∀ a, ψ (α a) = AdicCompletion.of _ _ a := by
    have hcomp : ψ.comp α = algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)) :=
      IsLocalization.ringHom_ext n₀.primeCompl (RingHom.ext fun e₀ => by
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hα, hψ])
    intro a
    have := congrArg (fun F => F a) hcomp
    simp only [RingHom.comp_apply] at this
    rw [this, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hbij := finiteAlgebra_bijective_to_adicCompletion α ψ h1
    (finiteAlgebra_tensor_exists_sub_mem_pow n n₀ hn₀ α hα) h3 h4
  refine ⟨RingEquiv.ofBijective ψ hbij, fun e₀ => ?_⟩
  rw [RingEquiv.ofBijective_apply, ← hα, h1]

theorem finiteAlgebra_localization_equiv_adicCompletion {V₀ : Type*} [CommRing V₀] [IsLocalRing V₀]
    [IsNoetherianRing V₀] {E₀ : Type*} [CommRing E₀] [Algebra V₀ E₀] [Module.Finite V₀ E₀]
    (n : MaximalSpectrum (AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀)) :
    ∃ φ : Localization.AtPrime n.asIdeal ≃+*
      AdicCompletion (maximalIdeal (Localization.AtPrime (n.asIdeal.comap
          (Algebra.TensorProduct.includeRight :
            E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).toRingHom)))
        (Localization.AtPrime (n.asIdeal.comap
          (Algebra.TensorProduct.includeRight :
            E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).toRingHom)),
      ∀ e₀ : E₀, φ (algebraMap _ (Localization.AtPrime n.asIdeal) ((1 : AdicCompletion
          (maximalIdeal V₀) V₀) ⊗ₜ[V₀] e₀)) =
        AdicCompletion.of _ _ (algebraMap E₀ _ e₀) := by
  have : IsNoetherianRing E₀ := isNoetherian_of_tower V₀ inferInstance
  have : IsNoetherianRing (Localization.AtPrime (n.asIdeal.comap
      (Algebra.TensorProduct.includeRight :
        E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).toRingHom)) :=
    IsLocalization.isNoetherianRing (n.asIdeal.comap (Algebra.TensorProduct.includeRight :
      E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).toRingHom).primeCompl _
      inferInstance
  exact finiteAlgebra_tensor_exists_equiv n _ (fun _ => Iff.rfl)
    (Localization.localRingHom _ n.asIdeal (Algebra.TensorProduct.includeRight :
      E₀ →ₐ[V₀] AdicCompletion (maximalIdeal V₀) V₀ ⊗[V₀] E₀).toRingHom rfl)
    (fun _ => Localization.localRingHom_to_map _ _ _ _ _)
    (fun a ha => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      exact fun hu => ha ((Localization.isLocalHom_localRingHom _ _ _ _).map_nonunit a hu))

end LargeCharacteristic
