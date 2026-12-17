import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.RegularityTools

noncomputable section

universe u

open Polynomial IsLocalRing

namespace LargeCharacteristic

namespace Excellent

theorem regularityField_separable {k K S : Type u} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [CommRing S] [Algebra k S]
    [IsRegularRing S] : IsRegularRing (TensorProduct k S K) := by
  have : Algebra.EssFiniteType S (TensorProduct k S K) := inferInstance
  have : IsNoetherianRing (TensorProduct k S K) :=
    Algebra.EssFiniteType.isNoetherianRing S (TensorProduct k S K)
  have : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  have : Algebra.FormallyUnramified S (TensorProduct k S K) :=
    Algebra.FormallyUnramified.base_change S
  have : Module.Flat S (TensorProduct k S K) := inferInstance
  rw [isRegularRing_iff]
  intro Q hQ
  have : Q.LiesOver (Q.comap (algebraMap S (TensorProduct k S K))) := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver (Q.comap (algebraMap S (TensorProduct k S K))) Q
  have : Algebra.FormallyUnramified S (Localization.AtPrime Q) :=
    Algebra.FormallyUnramified.comp S (TensorProduct k S K) _
  have : Algebra.FormallyUnramified (Localization.AtPrime (Q.comap (algebraMap S _)))
      (Localization.AtPrime Q) := Algebra.FormallyUnramified.of_restrictScalars S _ _
  have : Algebra.EssFiniteType (Localization.AtPrime (Q.comap (algebraMap S _)))
      (Localization.AtPrime Q) := Algebra.EssFiniteType.of_comp S _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime (Q.comap (algebraMap S _)))
      (Localization.AtPrime Q)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]
    infer_instance
  have hm := Algebra.FormallyUnramified.map_maximalIdeal
    (R := Localization.AtPrime (Q.comap (algebraMap S (TensorProduct k S K))))
    (S := Localization.AtPrime Q)
  have : ((maximalIdeal (Localization.AtPrime (Q.comap (algebraMap S _)))).map
      (algebraMap _ (Localization.AtPrime Q))).IsMaximal := by
    rw [hm]; exact maximalIdeal.isMaximal _
  let : Field (Localization.AtPrime Q ⧸ (maximalIdeal (Localization.AtPrime (Q.comap
      (algebraMap S _)))).map (algebraMap _ (Localization.AtPrime Q))) := Ideal.Quotient.field _
  exact regularityTools_of_flat (A := Localization.AtPrime (Q.comap (algebraMap S (TensorProduct k S K))))

theorem regularityField_isRegularRing_of_isLocalization {B B' : Type*} [CommRing B] [CommRing B']
    [Algebra B B'] (M : Submonoid B) [IsLocalization M B'] [IsRegularRing B] : IsRegularRing B' := by
  have : IsNoetherianRing B' := IsLocalization.isNoetherianRing M B' inferInstance
  rw [isRegularRing_iff]
  intro Q hQ
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap B B')) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime Q) Q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (Q.comap (algebraMap B B')).primeCompl
      (Localization.AtPrime (Q.comap (algebraMap B B'))) (Localization.AtPrime Q)).toRingEquiv

theorem regularityField_pow_mem_range_adjoinRoot {p : ℕ} [hp : Fact p.Prime] {A : Type*}
    [CommRing A] [CharP A p] (a : A) (x : AdjoinRoot (X ^ p - C a : A[X])) :
    ∃ c : A, x ^ p = algebraMap A _ c := by
  by_cases hB : Nontrivial (AdjoinRoot (X ^ p - C a : A[X]))
  · have : CharP (AdjoinRoot (X ^ p - C a : A[X])) p :=
      (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
        rw [← map_natCast (algebraMap A (AdjoinRoot (X ^ p - C a : A[X]))), CharP.cast_eq_zero,
          map_zero])
    have hroot : AdjoinRoot.root (X ^ p - C a : A[X]) ^ p = algebraMap A _ a := by
      have h := AdjoinRoot.aeval_eq (f := (X ^ p - C a : A[X])) (X ^ p - C a)
      rw [AdjoinRoot.mk_self] at h
      simpa [sub_eq_zero] using h
    induction x using AdjoinRoot.induction_on with
    | ih g =>
      refine ⟨∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i ^ p * a ^ i, ?_⟩
      rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range, sum_pow_char, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.smul_pow, ← pow_mul, mul_comm i p, pow_mul, hroot, Algebra.smul_def, map_mul, map_pow,
        map_pow]
  · rw [not_nontrivial_iff_subsingleton] at hB
    exact ⟨0, Subsingleton.elim _ _⟩

theorem regularityField_isLocalRing_adjoinRoot {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    [IsLocalRing A] [CharP A p] (a : A) : IsLocalRing (AdjoinRoot (X ^ p - C a : A[X])) := by
  have : Nontrivial (AdjoinRoot (X ^ p - C a : A[X])) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have hdvd : (X ^ p - C a : A[X]) ∣ 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_one]; exact h.symm
    have hu := isUnit_of_dvd_one hdvd
    rw [(monic_X_pow_sub_C a hp.out.ne_zero).isUnit_iff] at hu
    have h2 := congrArg natDegree hu
    rw [natDegree_X_pow_sub_C, natDegree_one] at h2
    exact hp.out.ne_zero h2
  have : CharP (AdjoinRoot (X ^ p - C a : A[X])) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap A (AdjoinRoot (X ^ p - C a : A[X]))), CharP.cast_eq_zero,
        map_zero])
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨c, hc⟩ := regularityField_pow_mem_range_adjoinRoot a x
  have h1 : (1 - x) ^ p = algebraMap A _ (1 - c) := by
    rw [sub_pow_char, one_pow, hc, map_sub, map_one]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with h | h
  · left
    exact (isUnit_pow_iff hp.out.ne_zero).mp (hc ▸ h.map _)
  · right
    exact (isUnit_pow_iff hp.out.ne_zero).mp (h1 ▸ h.map _)

attribute [local instance] Polynomial.algebra in
theorem regularityField_isRegularRing_of_adjoinRoot {p : ℕ} [hp : Fact p.Prime] {R : Type*}
    [CommRing R] [IsNoetherianRing R] (hpR : (p : R) = 0) (a : R)
    [hreg : IsRegularRing (AdjoinRoot (X ^ p - C a : R[X]))] : IsRegularRing R := by
  rw [isRegularRing_iff]
  intro P hP
  have : CharP (Localization.AtPrime P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap R (Localization.AtPrime P)), hpR, map_zero])
  have : IsRegularRing (R[X] ⧸ Ideal.span {(X ^ p - C a : R[X])}) := hreg
  have : IsLocalization (P.primeCompl.map (C : R →+* R[X])) (Localization.AtPrime P)[X] :=
    Polynomial.isLocalization _ _
  have : IsRegularRing ((Localization.AtPrime P)[X] ⧸
      (Ideal.span {(X ^ p - C a : R[X])}).map (algebraMap R[X] (Localization.AtPrime P)[X])) :=
    regularityField_isRegularRing_of_isLocalization
      (Algebra.algebraMapSubmonoid (R[X] ⧸ Ideal.span {(X ^ p - C a : R[X])})
        (P.primeCompl.map (C : R →+* R[X])))
  have hI : (Ideal.span {(X ^ p - C a : R[X])}).map (algebraMap R[X] (Localization.AtPrime P)[X]) =
      Ideal.span {(X ^ p - C (algebraMap R (Localization.AtPrime P) a))} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {Polynomial.map (algebraMap R (Localization.AtPrime P)) (X ^ p - C a)} = _
    simp
  have : IsRegularRing (AdjoinRoot
      (X ^ p - C (algebraMap R (Localization.AtPrime P) a) : (Localization.AtPrime P)[X])) :=
    IsRegularRing.of_ringEquiv (Ideal.quotEquivOfEq hI)
  have := regularityField_isLocalRing_adjoinRoot (algebraMap R (Localization.AtPrime P) a)
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (AdjoinRoot
      (X ^ p - C (algebraMap R (Localization.AtPrime P) a) : (Localization.AtPrime P)[X]))
  exact regularityTools_of_adjoinRoot (algebraMap R (Localization.AtPrime P) a)

theorem regularityField_isRegularRing_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    IsRegularRing R := by
  have : IsNoetherianRing R := inferInstance
  rw [isRegularRing_iff]
  intro P hP
  exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem P P.zero_mem (isUnit_of_subsingleton 0))).elim

theorem regularityField_isRegularRing_of_powerBasis {p : ℕ} [hp : Fact p.Prime]
    {k F E S : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [CommRing S] [Algebra k S] (pb : PowerBasis F E) (hdim : pb.dim = p)
    (a : F) (ha : pb.gen ^ p = algebraMap F E a) [IsNoetherianRing (TensorProduct k F S)]
    (hpR : (p : TensorProduct k F S) = 0) (hE : IsRegularRing (TensorProduct k E S)) :
    IsRegularRing (TensorProduct k F S) := by
  by_cases hR : Nontrivial (TensorProduct k F S)
  swap
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact regularityField_isRegularRing_of_subsingleton _
  let : Algebra (TensorProduct k F S) (TensorProduct k E S) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F E) (AlgHom.id k S)).toRingHom.toAlgebra
  have hsc : IsScalarTower F (TensorProduct k F S) (TensorProduct k E S) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have H : (algebraMap (TensorProduct k F S) (TensorProduct k E S)).comp
      Algebra.TensorProduct.includeRight.toRingHom = Algebra.TensorProduct.includeRight.toRingHom := by
    ext s
    simp [RingHom.algebraMap_toAlgebra]
  have hpo : Algebra.IsPushout F E (TensorProduct k F S) (TensorProduct k E S) :=
    Algebra.IsPushout.tensorProduct_tensorProduct k S F E H
  have ibc : IsBaseChange (TensorProduct k F S)
      (IsScalarTower.toAlgHom F E (TensorProduct k E S)).toLinearMap := hpo.symm.out
  have hmonic : (X ^ p - C (algebraMap F (TensorProduct k F S) a)).Monic :=
    monic_X_pow_sub_C _ hp.out.ne_zero
  let φ : AdjoinRoot (X ^ p - C (algebraMap F (TensorProduct k F S) a)) →ₐ[TensorProduct k F S]
      TensorProduct k E S :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (algebraMap E (TensorProduct k E S) pb.gen) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      change _ - algebraMap (TensorProduct k F S) (TensorProduct k E S) _ = 0
      rw [← map_pow, ha,
        ← IsScalarTower.algebraMap_apply F (TensorProduct k F S) (TensorProduct k E S),
        ← IsScalarTower.algebraMap_apply F E (TensorProduct k E S), sub_self])
  have hd1 : (AdjoinRoot.powerBasis' hmonic).dim = pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C, hdim]
  have key : φ.toLinearMap = ((AdjoinRoot.powerBasis' hmonic).basis.equiv (ibc.basis pb.basis)
      (finCongr hd1)).toLinearMap := by
    refine (AdjoinRoot.powerBasis' hmonic).basis.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, IsBaseChange.basis_apply, AlgHom.toLinearMap_apply,
      PowerBasis.coe_basis, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, map_pow,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', map_pow]
    simp only [φ, AdjoinRoot.liftAlgHom_root]
    simp
    rfl
  have hbij : Function.Bijective φ := by
    have h2 : (φ : _ → TensorProduct k E S) = ((AdjoinRoot.powerBasis' hmonic).basis.equiv
        (ibc.basis pb.basis) (finCongr hd1) : _ → TensorProduct k E S) :=
      congrArg DFunLike.coe key
    rw [h2]
    exact LinearEquiv.bijective _
  have : IsRegularRing (AdjoinRoot (X ^ p - C (algebraMap F (TensorProduct k F S) a))) :=
    IsRegularRing.of_ringEquiv (AlgEquiv.ofBijective φ hbij).toRingEquiv.symm
  exact regularityField_isRegularRing_of_adjoinRoot hpR (algebraMap F (TensorProduct k F S) a)

theorem regularityField_isRegularRing_adjoin {F L A : Type*} [Field F] [Field L] [Algebra F L]
    {ι : Type*} [Finite ι] {x : ι → L} (hx : AlgebraicIndependent F x) [CommRing A] [Algebra F A]
    [IsRegularRing A] :
    IsRegularRing (TensorProduct F (IntermediateField.adjoin F (Set.range x)) A) := by
  have h1 : IsRegularRing (TensorProduct F (MvPolynomial ι F) A) :=
    IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm F _ _).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv F A).toRingEquiv).symm
  let : Algebra (TensorProduct F (MvPolynomial ι F) A) (TensorProduct F (FractionRing (MvPolynomial ι F)) A) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)))
      (AlgHom.id F A)).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι F) (TensorProduct F (MvPolynomial ι F) A)
      (TensorProduct F (FractionRing (MvPolynomial ι F)) A) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have : IsLocalization (Algebra.algebraMapSubmonoid (TensorProduct F (MvPolynomial ι F) A)
      (nonZeroDivisors (MvPolynomial ι F))) (TensorProduct F (FractionRing (MvPolynomial ι F)) A) :=
    IsLocalization.tensorProduct_tensorProduct F A (nonZeroDivisors (MvPolynomial ι F))
      (FractionRing (MvPolynomial ι F)) (by ext; simp [RingHom.algebraMap_toAlgebra])
  have h2 : IsRegularRing (TensorProduct F (FractionRing (MvPolynomial ι F)) A) :=
    regularityField_isRegularRing_of_isLocalization (Algebra.algebraMapSubmonoid
      (TensorProduct F (MvPolynomial ι F) A) (nonZeroDivisors (MvPolynomial ι F)))
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr hx.aevalEquivField (AlgEquiv.refl : A ≃ₐ[F] A)).toRingEquiv

theorem regularityField_descent {p : ℕ} [hp : Fact p.Prime] {k L L' S : Type u} [Field k]
    [CharP k p] [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [CommRing S] [Algebra k S] [IsNoetherianRing S]
    [Algebra.EssFiniteType k L] [FiniteDimensional L L'] [IsPurelyInseparable L L']
    (h : IsRegularRing (TensorProduct k L' S)) : IsRegularRing (TensorProduct k L S) := by
  have hCharL' : CharP L' p := charP_of_injective_algebraMap (algebraMap k L').injective p
  suffices H : ∀ n : ℕ, ∀ (F : Type u) [Field F] [Algebra k F] [Algebra F L']
      [IsScalarTower k F L'] [FiniteDimensional F L'] [IsPurelyInseparable F L']
      [Algebra.EssFiniteType k F], Module.finrank F L' = n → IsRegularRing (TensorProduct k F S) from
    H _ L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ _ _ _ _ _ hn
  have hCharF : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : ExpChar F p := ExpChar.prime hp.out
  have : IsNoetherianRing (TensorProduct k S F) :=
    Algebra.EssFiniteType.isNoetherianRing S (TensorProduct k S F)
  have : IsNoetherianRing (TensorProduct k F S) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k S F).toRingEquiv
  have hpR : (p : TensorProduct k F S) = 0 := by
    rw [← map_natCast (algebraMap k (TensorProduct k F S)), CharP.cast_eq_zero, map_zero]
  by_cases htop : ∀ x : L', x ∈ (algebraMap F L').range
  · have hbij : Function.Bijective (algebraMap F L') :=
      ⟨(algebraMap F L').injective, fun x => htop x⟩
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.congr
      (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k F L') hbij)
      (AlgEquiv.refl : S ≃ₐ[k] S)).toRingEquiv.symm
  push Not at htop
  obtain ⟨t, htF, a, ha⟩ : ∃ t : L', t ∉ (algebraMap F L').range ∧
      ∃ a : F, algebraMap F L' a = t ^ p := by
    classical
    obtain ⟨x, hx⟩ := htop
    have hex : ∃ m, x ^ p ^ m ∈ (algebraMap F L').range := IsPurelyInseparable.pow_mem F p x
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0
      have h1 := Nat.find_spec hex
      rw [h0, pow_zero, pow_one] at h1
      exact hx h1
    have ht : (x ^ p ^ (Nat.find hex - 1)) ^ p ∈ (algebraMap F L').range := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      exact Nat.find_spec hex
    exact ⟨_, Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos), ht⟩
  have hint : IsIntegral F t := Algebra.IsIntegral.isIntegral t
  have hirr : Irreducible (X ^ p - C a : F[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => htF ⟨b, ?_⟩
    apply frobenius_inj L' p
    simp only [frobenius_def, ← map_pow, hb, ha]
  have hmin : minpoly F t = X ^ p - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]) (monic_X_pow_sub_C a hp.out.ne_zero)).symm
  have hdim : (IntermediateField.adjoin.powerBasis hint).dim = p := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin, natDegree_X_pow_sub_C]
  have hgen : (IntermediateField.adjoin.powerBasis hint).gen ^ p =
      algebraMap F (IntermediateField.adjoin F {t}) a := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    ext
    simp [ha]
  have : Algebra.EssFiniteType k (IntermediateField.adjoin F {t}) :=
    Algebra.EssFiniteType.comp k F _
  have : IsScalarTower k (IntermediateField.adjoin F {t}) L' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsPurelyInseparable (IntermediateField.adjoin F {t}) L' :=
    IsPurelyInseparable.tower_top F _ L'
  have hlt : Module.finrank (IntermediateField.adjoin F {t}) L' < n := by
    have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F {t}) L'
    rw [(IntermediateField.adjoin.powerBasis hint).finrank, hdim, hn] at hmul
    have hpos : 0 < Module.finrank (IntermediateField.adjoin F {t}) L' := Module.finrank_pos
    have h2 : 2 ≤ p := hp.out.two_le
    rw [← hmul]
    nlinarith
  have hE := ih _ hlt (IntermediateField.adjoin F {t}) rfl
  exact regularityField_isRegularRing_of_powerBasis (IntermediateField.adjoin.powerBasis hint) hdim
    a hgen hpR hE

theorem regularityField_exists_finset_mem_adjoin {k K : Type*} [Field k] [Field K] [Algebra k K]
    {ι : Type*} (X : ι → K) (y : K) (hy : y ∈ IntermediateField.adjoin k (Set.range X)) :
    ∃ C : Finset k, ∀ (k'' : Type u) [Field k''] [Algebra k'' k] [Algebra k'' K]
      [IsScalarTower k'' k K], (C : Set k) ⊆ Set.range (algebraMap k'' k) →
        y ∈ IntermediateField.adjoin k'' (Set.range X) := by
  classical
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  refine ⟨P.coeffs ∪ Q.coeffs, fun k'' _ _ _ _ hC => ?_⟩
  have hP : P ∈ Set.range (MvPolynomial.map (algebraMap k'' k)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      (subset_trans (Finset.coe_subset.mpr Finset.subset_union_left) hC)
  have hQ : Q ∈ Set.range (MvPolynomial.map (algebraMap k'' k)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      (subset_trans (Finset.coe_subset.mpr Finset.subset_union_right) hC)
  obtain ⟨P', rfl⟩ := hP
  obtain ⟨Q', rfl⟩ := hQ
  rw [IntermediateField.mem_adjoin_iff_div]
  refine ⟨MvPolynomial.aeval X P', ?_, MvPolynomial.aeval X Q', ?_, ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P', rfl⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q', rfl⟩
  · simp [MvPolynomial.aeval_map_algebraMap]

theorem regularityField_isSeparable_of_coeff {F₀ E K : Type*} [Field F₀] [Field E] [Field K]
    [Algebra F₀ K] [Algebra E K] (y : K) (hy : IsSeparable F₀ y)
    (hc : ∀ n, algebraMap F₀ K ((minpoly F₀ y).coeff n) ∈ Set.range (algebraMap E K)) :
    IsSeparable E y := by
  have hl : (minpoly F₀ y).map (algebraMap F₀ K) ∈ Polynomial.lifts (algebraMap E K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n => by rw [coeff_map]; exact hc n
  obtain ⟨g, hg⟩ := Polynomial.mem_lifts _ |>.mp hl
  have hgsep : g.Separable := by
    rw [← separable_map (algebraMap E K), hg]
    exact Polynomial.Separable.map (f := algebraMap F₀ K) hy
  have hg0 : aeval y g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hg, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval]
  exact hgsep.of_dvd (minpoly.dvd E y hg0)

theorem regularityField_exists_pow_isSeparable {p : ℕ} [hp : Fact p.Prime] {F K : Type*} [Field F]
    [Field K] [Algebra F K] [CharP F p] [Algebra.IsAlgebraic F K] (s : Finset K) :
    ∃ e : ℕ, ∀ th ∈ s, IsSeparable F (th ^ p ^ e) := by
  have : ExpChar F p := ExpChar.prime hp.out
  have : ExpChar (separableClosure F K) p :=
    expChar_of_injective_algebraMap (algebraMap F (separableClosure F K)).injective p
  have hx : ∀ th : K, ∃ n, th ^ p ^ n ∈ separableClosure F K := fun th => by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F K) p th
    exact ⟨n, hy ▸ y.2⟩
  choose n hn using hx
  refine ⟨∑ th ∈ s, n th, fun th hth => ?_⟩
  rw [← mem_separableClosure_iff]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hth : n th ≤ ∑ th ∈ s, n th)
  rw [hd, pow_add, pow_mul]
  exact pow_mem (hn th) _

theorem regularityField_pow_mem_of_adjoin {p : ℕ} [hp : Fact p.Prime] {k K : Type*} [Field k]
    [Field K] [Algebra k K] [CharP K p] (e : ℕ) (s : Set K)
    (hs : IntermediateField.adjoin k s = ⊤) (T : Subfield K)
    (hk : ∀ c : k, algebraMap k K c ^ p ^ e ∈ T) (hs' : ∀ th ∈ s, th ^ p ^ e ∈ T) (x : K) :
    x ^ p ^ e ∈ T := by
  have : ExpChar K p := ExpChar.prime hp.out
  let T' : IntermediateField k K := (T.comap (iterateFrobenius K p e)).toIntermediateField
    (fun c => by simpa [iterateFrobenius_def] using hk c)
  have hle : IntermediateField.adjoin k s ≤ T' :=
    IntermediateField.adjoin_le_iff.mpr fun th hth => by
      change iterateFrobenius K p e th ∈ T
      simpa [iterateFrobenius_def] using hs' th hth
  have hx : x ∈ T' := hle (hs ▸ IntermediateField.mem_top)
  change iterateFrobenius K p e x ∈ T at hx
  simpa [iterateFrobenius_def] using hx

def regularityFieldCopy (A : Type u) : Type u := A

instance (A : Type u) [h : Field A] : Field (regularityFieldCopy A) := h

theorem regularityField_finitelyGenerated {p : ℕ} [Fact p.Prime] {k S K : Type u} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] [IsNoetherianRing S] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K]
    (hS : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
      IsRegularRing (TensorProduct k S k')) :
    IsRegularRing (TensorProduct k S K) := by
  have hp : Fact p.Prime := ‹_›
  classical
  have hCK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar K p := ExpChar.prime hp.out
  have : ExpChar k p := ExpChar.prime hp.out

  obtain ⟨s, hs⟩ := IntermediateField.fg_top k K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (s : Set K)
  have : Finite t := (s.finite_toSet.subset hts).to_subtype
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) K :=
    ht.isAlgebraic_field
  have hCF : CharP (IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p

  obtain ⟨e, he⟩ := regularityField_exists_pow_isSeparable (p := p)
    (F := IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) s

  have hkey : ∀ y : K, y ∈ IntermediateField.adjoin k (Set.range (Subtype.val : t → K)) →
      ∃ C : Finset k, ∀ (k'' : Type u) [Field k''] [Algebra k'' k] [Algebra k'' K]
        [IsScalarTower k'' k K], (C : Set k) ⊆ Set.range (algebraMap k'' k) →
          y ∈ IntermediateField.adjoin k'' (Set.range (Subtype.val : t → K)) :=
    fun y hy => regularityField_exists_finset_mem_adjoin _ y hy
  choose! Cf hCf using hkey
  let Y : Finset K := s.biUnion fun th => (minpoly (IntermediateField.adjoin k
    (Set.range (Subtype.val : t → K))) (th ^ p ^ e)).support.image fun n =>
      algebraMap (IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) K
        ((minpoly (IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) (th ^ p ^ e)).coeff n)
  let C : Finset k := Y.biUnion Cf

  let K₀ : Subfield k := (iterateFrobenius k p e).fieldRange
  let k₂ : IntermediateField K₀ k := IntermediateField.adjoin K₀ (C : Set k)
  have : FiniteDimensional K₀ k₂ := IntermediateField.finiteDimensional_adjoin fun c _ => by
    refine ⟨X ^ p ^ e - Polynomial.C ⟨c ^ p ^ e, c, by simp [iterateFrobenius_def]⟩,
      monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    rfl

  let : Algebra (regularityFieldCopy k₂) k := (algebraMap k₂ k).toAlgebra
  let : Algebra (regularityFieldCopy k₂) K :=
    ((algebraMap k K).comp (algebraMap (regularityFieldCopy k₂) k)).toAlgebra
  have : IsScalarTower (regularityFieldCopy k₂) k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra k (regularityFieldCopy k₂) :=
    ((algebraMap K₀ k₂).comp (iterateFrobenius k p e).rangeRestrictField).toAlgebra
  have hσbij : Function.Bijective (iterateFrobenius k p e).rangeRestrictField :=
    ⟨(iterateFrobenius k p e).rangeRestrictField.injective, by
      rintro ⟨_, c, rfl⟩
      exact ⟨c, rfl⟩⟩
  have hσ : ∀ a : K₀, (iterateFrobenius k p e).rangeRestrictField
      ((RingEquiv.ofBijective _ hσbij).symm a) = a :=
    fun a => (RingEquiv.ofBijective _ hσbij).apply_symm_apply a
  let f : k₂ →ₛₗ[(RingEquiv.ofBijective _ hσbij).symm.toRingHom] regularityFieldCopy k₂ :=
    { toFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun a y => by
        change (a • y : k₂) = (algebraMap k (regularityFieldCopy k₂)
          ((RingEquiv.ofBijective _ hσbij).symm a) * (show regularityFieldCopy k₂ from y) :
            regularityFieldCopy k₂)
        rw [Algebra.smul_def]
        change (a • y : k₂) = (algebraMap K₀ k₂ ((iterateFrobenius k p e).rangeRestrictField
          ((RingEquiv.ofBijective _ hσbij).symm a)) * y : k₂)
        rw [hσ, Algebra.smul_def] }
  have : Module.Finite k (regularityFieldCopy k₂) := Module.Finite.of_surjective f fun y => ⟨y, rfl⟩
  have hA1 : IsRegularRing (TensorProduct k (regularityFieldCopy k₂) S) := by
    have := @hS (regularityFieldCopy k₂) _ _ this
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k S _).toRingEquiv

  have hCsub : (C : Set k) ⊆ Set.range (algebraMap (regularityFieldCopy k₂) k) := fun c hc =>
    ⟨(⟨c, IntermediateField.subset_adjoin _ _ hc⟩ : k₂), rfl⟩
  have hX2 : AlgebraicIndependent (regularityFieldCopy k₂) (Subtype.val : t → K) :=
    ht.1.restrictScalars (K := k) fun a b h => Subtype.ext h
  have hA2 : IsRegularRing (TensorProduct (regularityFieldCopy k₂)
      (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
      (TensorProduct k (regularityFieldCopy k₂) S)) :=
    regularityField_isRegularRing_adjoin hX2

  have hsep : ∀ th ∈ s, IsSeparable
      (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
      (th ^ p ^ e) := by
    intro th hth
    refine regularityField_isSeparable_of_coeff _ (he th hth) fun n => ?_
    by_cases hn : n ∈ (minpoly (IntermediateField.adjoin k (Set.range (Subtype.val : t → K)))
      (th ^ p ^ e)).support
    · have hY : algebraMap (IntermediateField.adjoin k (Set.range (Subtype.val : t → K))) K
          ((minpoly (IntermediateField.adjoin k (Set.range (Subtype.val : t → K)))
            (th ^ p ^ e)).coeff n) ∈ Y :=
        Finset.mem_biUnion.mpr ⟨th, hth, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩
      have hmem := hCf _ ((minpoly (IntermediateField.adjoin k (Set.range (Subtype.val : t → K)))
        (th ^ p ^ e)).coeff n).2 (regularityFieldCopy k₂)
        (subset_trans (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Cf hY)) hCsub)
      exact ⟨⟨_, hmem⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
      exact ⟨0, map_zero _⟩
  have : Finite ((fun th => th ^ p ^ e) '' (s : Set K)) := (s.finite_toSet.image _).to_subtype
  have : FiniteDimensional
      (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
      (IntermediateField.adjoin
        (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
        ((fun th => th ^ p ^ e) '' (s : Set K))) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨th, hth, rfl⟩
      exact (hsep th hth).isIntegral)
  have : Algebra.IsSeparable
      (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
      (IntermediateField.adjoin
        (IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K)))
        ((fun th => th ^ p ^ e) '' (s : Set K))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ K).mpr (by
      rintro _ ⟨th, hth, rfl⟩
      exact hsep th hth)
  set E := IntermediateField.adjoin (regularityFieldCopy k₂) (Set.range (Subtype.val : t → K))
    with hE_def
  set M := IntermediateField.adjoin E ((fun th => th ^ p ^ e) '' (s : Set K)) with hM_def
  have hA3 : IsRegularRing (TensorProduct E
      (TensorProduct (regularityFieldCopy k₂) E (TensorProduct k (regularityFieldCopy k₂) S)) M) :=
    regularityField_separable

  let : Algebra k M := ((algebraMap (regularityFieldCopy k₂) M).comp
    (algebraMap k (regularityFieldCopy k₂))).toAlgebra
  have : IsScalarTower k (regularityFieldCopy k₂) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hMS : IsRegularRing (TensorProduct k M S) :=
    IsRegularRing.of_ringEquiv ((((Algebra.TensorProduct.comm E _ M).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange (regularityFieldCopy k₂) E M M
        (TensorProduct k (regularityFieldCopy k₂) S)).toRingEquiv).trans
      (Algebra.TensorProduct.cancelBaseChange k (regularityFieldCopy k₂) M M S).toRingEquiv))

  have hTM : ∀ z : regularityFieldCopy k₂, algebraMap (regularityFieldCopy k₂) K z ∈ M := fun z => by
    rw [IsScalarTower.algebraMap_apply (regularityFieldCopy k₂) E K]
    exact M.algebraMap_mem _
  have hψ : ∀ x : K, x ^ p ^ e ∈ M := by
    refine regularityField_pow_mem_of_adjoin e (s : Set K) hs M.toSubfield (fun c => ?_)
      (fun th hth => IntermediateField.subset_adjoin _ _ ⟨th, hth, rfl⟩)
    have h1 : algebraMap k K c ^ p ^ e =
        algebraMap (regularityFieldCopy k₂) K (algebraMap k (regularityFieldCopy k₂) c) := by
      rw [← map_pow]
      rfl
    rw [h1]
    exact hTM _
  let ψ : K →+* M :=
    { toFun := fun x => ⟨x ^ p ^ e, hψ x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_pow]
      map_zero' := by ext; simp [hp.out.ne_zero]
      map_add' := fun x y => by ext; simp [add_pow_char_pow] }
  let : Algebra K M := ψ.toAlgebra
  have hψ' : ∀ x : K, ((algebraMap K M x : M) : K) = x ^ p ^ e := fun _ => rfl
  have : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    rw [hψ', ← map_pow]
    rfl
  have : IsPurelyInseparable K M := (isPurelyInseparable_iff_pow_mem K p).mpr fun m =>
    ⟨e, (m : K), Subtype.ext (by rw [hψ']; rfl)⟩

  have hCM : ∀ c ∈ (C : Set k), algebraMap k K c ∈ M := fun c hc => by
    obtain ⟨z, hz⟩ := hCsub hc
    rw [← hz, ← IsScalarTower.algebraMap_apply]
    exact hTM z
  have hXM : ∀ i : t, (i : K) ∈ M := fun i => by
    have hi : (i : K) ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : ((⟨(i : K), hi⟩ : E) : K) ∈ M := M.algebraMap_mem (⟨(i : K), hi⟩ : E)
    exact h2
  have : FiniteDimensional K M := by
    let G : Set M := {m | (m : K) ∈ (algebraMap k K '' (C : Set k)) ∪ Set.range (Subtype.val : t → K)}
    have hGfin : G.Finite := ((C.finite_toSet.image _).union (Set.finite_range _)).preimage
      Subtype.val_injective.injOn
    have : Finite G := hGfin.to_subtype
    have hfd : FiniteDimensional K (IntermediateField.adjoin K G) :=
      IntermediateField.finiteDimensional_adjoin fun m _ => Algebra.IsIntegral.isIntegral m
    have htop : IntermediateField.adjoin K G = ⊤ := by
      rw [eq_top_iff]
      intro m _
      let Nk : Subfield K := Subfield.map (algebraMap M K) (IntermediateField.adjoin K G).toSubfield
      have hN : ∀ y : K, ∀ h : y ∈ M, (⟨y, h⟩ : M) ∈ IntermediateField.adjoin K G → y ∈ Nk :=
        fun y h hy => Subfield.mem_map.mpr ⟨⟨y, h⟩, hy, rfl⟩
      have hpowN : ∀ x : K, x ^ p ^ e ∈ Nk := fun x =>
        hN _ (hψ x) ((IntermediateField.adjoin K G).algebraMap_mem x)
      have hk₂ : k₂.toSubfield ≤ Nk.comap (algebraMap k K) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro z (⟨⟨_, c, rfl⟩, rfl⟩ | hz)
        · show algebraMap k K (iterateFrobenius k p e c) ∈ Nk
          rw [iterateFrobenius_def, map_pow]
          exact hpowN _
        · exact hN _ (hCM z hz) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨z, hz, rfl⟩))
      have hE : E.toSubfield ≤ Nk := by
        rw [hE_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro y (⟨z, rfl⟩ | ⟨i, rfl⟩)
        · exact hk₂ (show ((show k₂ from z) : k) ∈ k₂.toSubfield from (show k₂ from z).2)
        · exact hN _ (hXM i) (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
      have hM : M.toSubfield ≤ Nk := by
        rw [hM_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro y (⟨z, rfl⟩ | ⟨th, _, rfl⟩)
        · exact hE z.2
        · exact hpowN th
      obtain ⟨m', hm', hmm'⟩ := Subfield.mem_map.mp (hM m.2)
      have hm'' : m' = m := Subtype.ext hmm'
      rw [← hm'']
      exact hm'
    rw [htop] at hfd
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hKS := regularityField_descent (p := p) (L := K) (L' := M) (S := S) hMS
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k K S).toRingEquiv

end Excellent

end LargeCharacteristic

end
