import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.Points
import LargeCharacteristic.Foundations.Dimension

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

private theorem localisation_coe_algebraMap (S : Subalgebra R (Laurent R r)) (b : R) :
    ((algebraMap R S b : S) : Laurent R r) = AddMonoidAlgebra.single 0 b := by
  rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
  rfl

theorem degreeSet_comap_of_isLocalization {R' : Type*} [CommRing R'] {S : Subalgebra R (Laurent R r)}
    {S' : Subalgebra R' (Laurent R' r)} (hS : IsGradedSubalgebra S) (hS' : IsGradedSubalgebra S')
    (ρ : R →+* R') (φ : S →+* S')
    (hφ : ∀ (x : S) (l : Fin r → ℤ), (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (a : R) (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R S a) S')
    (Q' : Ideal S') [Q'.IsPrime] :
    degreeSet (Q'.comap φ) = degreeSet Q' ∧
      (IsHomogeneousIdealOf Q' ↔ IsHomogeneousIdealOf (Q'.comap φ)) ∧
      Nonempty (Localization.AtPrime (Q'.comap φ) ≃+* Localization.AtPrime Q') := by
  classical
  letI := φ.toAlgebra
  have hφa : ∀ n : ℕ, ((φ (algebraMap R S a ^ n) : S') : Laurent R' r) =
      AddMonoidAlgebra.single 0 (ρ (a ^ n)) := by
    intro n
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ, ← map_pow, localisation_coe_algebraMap, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hu : ∀ n : ℕ, IsUnit (φ (algebraMap R S a ^ n)) := by
    intro n
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (algebraMap R S a) : IsUnit (algebraMap S S' _)).pow n
  have key : ∀ (x : S) (y : S') (n : ℕ), y * φ (algebraMap R S a ^ n) = φ x →
      ∀ l (h : Laurent.component (y : Laurent R' r) l ∈ S'),
        φ ⟨Laurent.component (x : Laurent R r) l, hS _ x.2 l⟩ = ⟨_, h⟩ * φ (algebraMap R S a ^ n) := by
    intro x y n hxy l h
    have hc : ∀ m, (y : Laurent R' r).coeff m * ρ (a ^ n) = ρ ((x : Laurent R r).coeff m) := by
      intro m
      have h1 := congrArg (fun w : S' => (w : Laurent R' r).coeff m) hxy
      simp only [Subalgebra.coe_mul, hφa, AddMonoidAlgebra.coeff_mul_single_apply, hφ, neg_zero,
        add_zero] at h1
      exact h1
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ, Subalgebra.coe_mul, hφa, AddMonoidAlgebra.coeff_mul_single_apply]
    show ρ ((Laurent.monomial l ((x : Laurent R r).coeff l)).coeff m) =
      (Laurent.monomial l ((y : Laurent R' r).coeff l)).coeff (m + -0) * ρ (a ^ n)
    simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, neg_zero,
      add_zero]
    split_ifs with hlm
    · subst hlm
      exact (hc l).symm
    · simp
  have hφcomp : ∀ (x : S) l, (⟨Laurent.component ((φ x : S') : Laurent R' r) l, hS' _ (φ x).2 l⟩ : S') =
      φ ⟨Laurent.component (x : Laurent R r) l, hS _ x.2 l⟩ := by
    intro x l
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ]
    show (Laurent.monomial l ((φ x : Laurent R' r).coeff l)).coeff m =
      ρ ((Laurent.monomial l ((x : Laurent R r).coeff l)).coeff m)
    simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hφ]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · ext l
    constructor
    · rintro ⟨x, hx, hxQ⟩
      exact ⟨φ x, fun m hm => by rw [hφ, hx m hm, map_zero], hxQ⟩
    · rintro ⟨y, hy, hyQ⟩
      obtain ⟨n, x, hxy⟩ := IsLocalization.Away.surj (algebraMap R S a) y
      have hxy' : y * φ (algebraMap R S a ^ n) = φ x := by
        rw [map_pow]
        exact hxy
      have hyl : Laurent.component (y : Laurent R' r) l ∈ S' := hS' _ y.2 l
      have hk := key x y n hxy' l hyl
      have hyy : (⟨_, hyl⟩ : S') = y := Subtype.ext (eq_monomial_of_isHomogeneousOfDegree hy).symm
      rw [hyy] at hk
      refine ⟨⟨_, hS _ x.2 l⟩, Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
      intro hmem
      have h1 : φ ⟨_, hS _ x.2 l⟩ ∈ Q' := hmem
      rw [hk] at h1
      exact hyQ ((Ideal.mul_unit_mem_iff_mem Q' (hu n)).1 h1)
  · constructor
    · intro hQ' x hx l hl
      show φ ⟨_, hl⟩ ∈ Q'
      have h1 := hQ' (φ x) hx l (hS' _ (φ x).2 l)
      rwa [hφcomp x l] at h1
    · intro hQc y hy l hl
      obtain ⟨n, x, hxy⟩ := IsLocalization.Away.surj (algebraMap R S a) y
      have hxy' : y * φ (algebraMap R S a ^ n) = φ x := by
        rw [map_pow]
        exact hxy
      have hxQ : x ∈ Q'.comap φ := by
        show φ x ∈ Q'
        rw [← hxy']
        exact Q'.mul_mem_right _ hy
      have h2 : φ ⟨_, hS _ x.2 l⟩ ∈ Q' := hQc x hxQ l (hS _ x.2 l)
      rw [key x y n hxy' l hl] at h2
      exact (Ideal.mul_unit_mem_iff_mem Q' (hu n)).1 h2
  · have : IsLocalization.AtPrime (Localization.AtPrime Q') (Q'.comap (algebraMap S S')) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers (algebraMap R S a)) (S := S') (T := Localization.AtPrime Q') Q'
    exact ⟨(IsLocalization.algEquiv (Q'.comap φ).primeCompl (Localization.AtPrime (Q'.comap φ))
      (Localization.AtPrime Q')).toRingEquiv⟩

theorem Stage.affine_basicOpen {X : Scheme.{u}} (st : Stage X) (U : X.affineOpens) (f : Γ(X, U)) :
    ∃ φ : (st.affine U).algebra →+* (st.affine (X.affineBasicOpen f)).algebra,
      (∀ (x : (st.affine U).algebra) (l : Fin st.r → ℤ),
        (φ x : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff l =
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
            ((x : Laurent Γ(X, U) st.r).coeff l)) ∧
      letI := φ.toAlgebra
      IsLocalization.Away (algebraMap Γ(X, U) (st.affine U).algebra f)
        (st.affine (X.affineBasicOpen f)).algebra := by
  classical
  let ρ : Γ(X, U) →+* Γ(X, X.affineBasicOpen f) := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  have hU : IsAffineOpen U.1 := U.2
  letI : Algebra Γ(X, U) Γ(X, X.affineBasicOpen f) := ρ.toAlgebra
  have hloc : IsLocalization.Away f Γ(X, X.affineBasicOpen f) := hU.isLocalization_basicOpen f
  have hρalg : algebraMap Γ(X, U) Γ(X, X.affineBasicOpen f) = ρ := rfl
  have hJ : ∀ l, ((st.affine U).J l).map ρ = (st.affine (X.affineBasicOpen f)).J l :=
    fun l => (st.J l).map_ideal_basicOpen U f
  have hmem : ∀ x : (st.affine U).algebra,
      (AddMonoidAlgebra.mapRingHom (Fin st.r → ℤ) ρ) (x : Laurent Γ(X, U) st.r) ∈
        (st.affine (X.affineBasicOpen f)).algebra := by
    intro x
    refine (st.affine (X.affineBasicOpen f)).mem_algebra.2 fun l => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, ← hJ]
    exact Ideal.mem_map_of_mem _ (x.2 l)
  let φ : (st.affine U).algebra →+* (st.affine (X.affineBasicOpen f)).algebra :=
    ((AddMonoidAlgebra.mapRingHom (Fin st.r → ℤ) ρ).comp
      (st.affine U).algebra.val.toRingHom).codRestrict _ hmem
  have hφ : ∀ (x : (st.affine U).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff l = ρ ((x : Laurent Γ(X, U) st.r).coeff l) :=
    fun x l => AddMonoidAlgebra.coeff_mapRingHom _ _ _
  refine ⟨φ, hφ, ?_⟩
  letI := φ.toAlgebra
  have hφalg : ∀ b : Γ(X, U), φ (algebraMap Γ(X, U) (st.affine U).algebra b) =
      algebraMap Γ(X, X.affineBasicOpen f) (st.affine (X.affineBasicOpen f)).algebra (ρ b) := by
    intro b
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ, localisation_coe_algebraMap, localisation_coe_algebraMap, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := hy
    show IsUnit (φ (algebraMap Γ(X, U) _ f ^ n))
    rw [map_pow, hφalg]
    have hf : IsUnit (ρ f) := IsLocalization.Away.algebraMap_isUnit f
    exact (hf.map _).pow n
  · intro z
    have hz : ∀ l, ∃ (c : Γ(X, U)) (n : ℕ), c ∈ (st.affine U).J l ∧
        (z : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff l * ρ f ^ n = ρ c := by
      intro l
      have h1 : (z : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff l ∈
          ((st.affine U).J l).map (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen f)) := by
        rw [hρalg, hJ]
        exact z.2 l
      obtain ⟨⟨⟨c, hc⟩, ⟨_, n, rfl⟩⟩, h2⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) _).1 h1
      exact ⟨c, n, hc, by rw [← map_pow]; exact h2⟩
    choose c n hcJ hcn using hz
    set s := (z : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff.support with hs
    set N := ∑ l ∈ s, n l with hN
    let xL : Laurent Γ(X, U) st.r := ∑ l ∈ s, AddMonoidAlgebra.single l (c l * f ^ (N - n l))
    have hxcoef : ∀ m, xL.coeff m = if m ∈ s then c m * f ^ (N - n m) else 0 := by
      intro m
      simp only [xL, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
    have hxmem : xL ∈ (st.affine U).algebra := by
      refine (st.affine U).mem_algebra.2 fun m => ?_
      rw [hxcoef]
      split_ifs
      · exact Ideal.mul_mem_right _ _ (hcJ m)
      · exact Ideal.zero_mem _
    refine ⟨(⟨xL, hxmem⟩, ⟨algebraMap Γ(X, U) _ f ^ N, N, rfl⟩), ?_⟩
    show z * φ (algebraMap Γ(X, U) _ f ^ N) = φ ⟨xL, hxmem⟩
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ, Subalgebra.coe_mul, ← map_pow, hφalg, localisation_coe_algebraMap,
      AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero]
    show _ = ρ (xL.coeff m)
    rw [hxcoef]
    split_ifs with hm
    · have hle : n m ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      simp only [map_mul, map_pow]
      rw [← hcn m, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    · rw [Finsupp.notMem_support_iff.1 hm, zero_mul, map_zero]
  · intro x y hxy
    have hcoef : ∀ m, ∃ n : ℕ, f ^ n * ((x : Laurent Γ(X, U) st.r).coeff m -
        (y : Laurent Γ(X, U) st.r).coeff m) = 0 := by
      intro m
      have h1 := congrArg (fun w : (st.affine (X.affineBasicOpen f)).algebra =>
        (w : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff m) hxy
      change (φ x : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff m =
        (φ y : Laurent Γ(X, X.affineBasicOpen f) st.r).coeff m at h1
      rw [hφ, hφ] at h1
      have h2 : algebraMap Γ(X, U) Γ(X, X.affineBasicOpen f) ((x : Laurent Γ(X, U) st.r).coeff m -
          (y : Laurent Γ(X, U) st.r).coeff m) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h1
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h2
      exact ⟨n, hn⟩
    choose n hn using hcoef
    set s := ((x : Laurent Γ(X, U) st.r) - (y : Laurent Γ(X, U) st.r)).coeff.support with hs
    set N := ∑ m ∈ s, n m with hN
    refine ⟨⟨algebraMap Γ(X, U) _ f ^ N, N, rfl⟩, ?_⟩
    show algebraMap Γ(X, U) _ f ^ N * x = algebraMap Γ(X, U) _ f ^ N * y
    rw [← sub_eq_zero, ← mul_sub, ← map_pow]
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [Subalgebra.coe_mul, localisation_coe_algebraMap,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, ZeroMemClass.coe_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Subalgebra.coe_sub]
    by_cases hm : m ∈ s
    · have hle : n m ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← Nat.sub_add_cancel hle, pow_add, mul_assoc,
        hn m, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, mul_zero]

section

variable {k : Type u} [Field k] {X : Scheme.{u}}

private def PointCorr (f : X ⟶ Spec (CommRingCat.of k)) (st : Stage X) (U V : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (q' : Ideal (st.affine V).algebra) (hq : q.IsPrime)
    (hq' : q'.IsPrime) : Prop :=
  degreeSet q' = degreeSet q ∧
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
    haveI := hq
    haveI := hq'
    ∃ φ : Localization.AtPrime q ≃ₐ[k] Localization.AtPrime q', ∀ j,
      φ (algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j)) =
        algebraMap (st.affine V).algebra (Localization.AtPrime q') ((st.affine V).tauElem j)

private theorem pointCorr_symm {f : X ⟶ Spec (CommRingCat.of k)} {st : Stage X} {U V : X.affineOpens}
    {q : Ideal (st.affine U).algebra} {q' : Ideal (st.affine V).algebra} {hq : q.IsPrime}
    {hq' : q'.IsPrime} (c : PointCorr f st U V q q' hq hq') : PointCorr f st V U q' q hq' hq := by
  letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  haveI := hq
  haveI := hq'
  obtain ⟨hd, φ, hφ⟩ := c
  refine ⟨hd.symm, φ.symm, fun j => ?_⟩
  rw [AlgEquiv.symm_apply_eq]
  exact (hφ j).symm

private theorem pointCorr_trans {f : X ⟶ Spec (CommRingCat.of k)} {st : Stage X}
    {U V W : X.affineOpens} {q : Ideal (st.affine U).algebra} {q' : Ideal (st.affine V).algebra}
    {q'' : Ideal (st.affine W).algebra} {hq : q.IsPrime} {hq' : q'.IsPrime} {hq'' : q''.IsPrime}
    (c1 : PointCorr f st U V q q' hq hq') (c2 : PointCorr f st V W q' q'' hq' hq'') :
    PointCorr f st U W q q'' hq hq'' := by
  letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  letI : Algebra k Γ(X, W) := (baseRingHom f W).toAlgebra
  haveI := hq
  haveI := hq'
  haveI := hq''
  obtain ⟨hd1, φ1, hφ1⟩ := c1
  obtain ⟨hd2, φ2, hφ2⟩ := c2
  refine ⟨hd2.trans hd1, φ1.trans φ2, fun j => ?_⟩
  rw [AlgEquiv.trans_apply, hφ1, hφ2]

private theorem pointCorr_comap_primeIdealOf (V : X.affineOpens) (g : Γ(X, V)) (x : X)
    (hxV : x ∈ V.1) (hxW : x ∈ (X.affineBasicOpen g).1) :
    ((X.affineBasicOpen g).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap
      ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom : Γ(X, V) →+* Γ(X, X.affineBasicOpen g)) =
      (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  have hV : IsAffineOpen V.1 := V.2
  have hW : IsAffineOpen (X.affineBasicOpen g).1 := (X.affineBasicOpen g).2
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) V.1 hV (X.affineBasicOpen g).1 hW
    (X.basicOpen_le g) hxW
  have h2 := congrArg PrimeSpectrum.asIdeal h
  simp only [Scheme.Hom.appLE] at h2
  exact h2

private theorem pointCorr_comap (f : X ⟶ Spec (CommRingCat.of k)) (st : Stage X) (V : X.affineOpens)
    (g : Γ(X, V)) (φ : (st.affine V).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, V) st.r).coeff l))
    (hloc : letI := φ.toAlgebra
      IsLocalization.Away (algebraMap Γ(X, V) (st.affine V).algebra g)
        (st.affine (X.affineBasicOpen g)).algebra)
    (q' : Ideal (st.affine (X.affineBasicOpen g)).algebra) (hq' : q'.IsPrime)
    (q : Ideal (st.affine V).algebra) (hq : q.IsPrime) (hqq : q = q'.comap φ) :
    PointCorr f st V (X.affineBasicOpen g) q q' hq hq' := by
  subst hqq
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  obtain ⟨hdeg, -, -⟩ := degreeSet_comap_of_isLocalization (st.affine V).algebra_isGraded
    (st.affine (X.affineBasicOpen g)).algebra_isGraded ρ φ hφ g hloc q'
  refine ⟨hdeg.symm, ?_⟩
  letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  letI : Algebra k Γ(X, X.affineBasicOpen g) := (baseRingHom f (X.affineBasicOpen g)).toAlgebra
  letI := φ.toAlgebra
  haveI := hloc
  haveI : IsLocalization.AtPrime (Localization.AtPrime q')
      (q'.comap (algebraMap (st.affine V).algebra (st.affine (X.affineBasicOpen g)).algebra)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap Γ(X, V) (st.affine V).algebra g)) (T := Localization.AtPrime q') q'
  let e := IsLocalization.algEquiv (q'.comap φ).primeCompl (Localization.AtPrime (q'.comap φ))
    (Localization.AtPrime q')
  have hρk : ∀ c : k, ρ (baseRingHom f V c) = baseRingHom f (X.affineBasicOpen g) c := by
    intro c
    simp only [baseRingHom, RingHom.comp_apply]
    show (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom _ = _
    rw [← Functor.map_comp]
    rfl
  have hφb : ∀ b : Γ(X, V), φ (algebraMap Γ(X, V) (st.affine V).algebra b) =
      algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra (ρ b) := by
    intro b
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ, localisation_coe_algebraMap, localisation_coe_algebraMap, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> first | rfl | exact map_zero _
  have hφk : ∀ c : k, φ (algebraMap k (st.affine V).algebra c) =
      algebraMap k (st.affine (X.affineBasicOpen g)).algebra c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k Γ(X, V) (st.affine V).algebra, hφb,
      IsScalarTower.algebraMap_apply k Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra]
    congr 1
    exact hρk c
  have hφτ : ∀ j, φ ((st.affine V).tauElem j) = (st.affine (X.affineBasicOpen g)).tauElem j := by
    intro j
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ]
    simp only [AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> first | rfl | exact map_zero _ | exact map_one _
  refine ⟨AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ?_, ?_⟩
  · intro c
    show e (algebraMap k (Localization.AtPrime (q'.comap φ)) c) = _
    rw [IsScalarTower.algebraMap_apply k (st.affine V).algebra (Localization.AtPrime (q'.comap φ)),
      AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply (st.affine V).algebra (st.affine (X.affineBasicOpen g)).algebra
        (Localization.AtPrime q'),
      IsScalarTower.algebraMap_apply k (st.affine (X.affineBasicOpen g)).algebra (Localization.AtPrime q')]
    congr 1
    exact hφk c
  · intro j
    show e _ = _
    rw [AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply (st.affine V).algebra (st.affine (X.affineBasicOpen g)).algebra
        (Localization.AtPrime q')]
    congr 1
    exact hφτ j

private theorem pointCorr_phi_algebraMap (st : Stage X) (V : X.affineOpens) (g : Γ(X, V))
    (φ : (st.affine V).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, V) st.r).coeff l)) :
    φ.comp (algebraMap Γ(X, V) (st.affine V).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra).comp
        ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom :
          Γ(X, V) →+* Γ(X, X.affineBasicOpen g)) := by
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have hφ' : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l = ρ ((x : Laurent Γ(X, V) st.r).coeff l) :=
    hφ
  refine RingHom.ext fun b => ?_
  show φ (algebraMap Γ(X, V) (st.affine V).algebra b) =
    algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra (ρ b)
  apply Subtype.ext
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  rw [hφ', localisation_coe_algebraMap, localisation_coe_algebraMap, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> first | rfl | exact map_zero _

private theorem pointCorr_of_basicOpen (st : Stage X)
    (V : X.affineOpens) (g : Γ(X, V)) (W : X.affineOpens) (hW : W = X.affineBasicOpen g) (x : X)
    (hxV : x ∈ V.1) (hxW : x ∈ W.1) (q' : Ideal (st.affine W).algebra)
    (hq' : (st.affine W).IsPoint q')
    (hqx : q'.comap (algebraMap Γ(X, W) (st.affine W).algebra) = (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal) :
    ∃ (q : Ideal (st.affine V).algebra) (hq : (st.affine V).IsPoint q),
      q.comap (algebraMap Γ(X, V) (st.affine V).algebra) = (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal ∧
      degreeSet q' = degreeSet q ∧
      ∀ (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K)), PointCorr f st V W q q' hq.1 hq'.1 := by
  subst hW
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen V g
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have := hq'.1
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization (st.affine V).algebra_isGraded
    (st.affine (X.affineBasicOpen g)).algebra_isGraded ρ φ hφ g hloc q'
  have hpt : (st.affine V).IsPoint (q'.comap φ) := by
    refine ⟨Ideal.comap_isPrime _ _, hhom.1 hq'.2.1, ?_⟩
    show st.lam ∈ degreeSet (q'.comap φ)
    rw [hdeg]
    exact hq'.2.2
  refine ⟨q'.comap φ, hpt, ?_, hdeg.symm,
    fun K _ f => pointCorr_comap f st V g φ hφ hloc q' hq'.1 _ hpt.1 rfl⟩
  have hPW : ((X.affineBasicOpen g).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap ρ =
      (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal := pointCorr_comap_primeIdealOf V g x hxV hxW
  have hcomm : φ.comp (algebraMap Γ(X, V) (st.affine V).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra).comp ρ :=
    pointCorr_phi_algebraMap st V g φ hφ
  rw [Ideal.comap_comap, hcomm, ← Ideal.comap_comap, hqx, hPW]

private theorem pointCorr_to_basicOpen (st : Stage X)
    (U : X.affineOpens) (a : Γ(X, U)) (W : X.affineOpens) (hW : W = X.affineBasicOpen a) (x : X)
    (hxU : x ∈ U.1) (hxW : x ∈ W.1) (q : Ideal (st.affine U).algebra)
    (hq : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ (q' : Ideal (st.affine W).algebra) (hq' : (st.affine W).IsPoint q'),
      q'.comap (algebraMap Γ(X, W) (st.affine W).algebra) = (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal ∧
      degreeSet q' = degreeSet q ∧
      ∀ (K : Type u) [Field K] (f : X ⟶ Spec (CommRingCat.of K)), PointCorr f st U W q q' hq.1 hq'.1 := by
  subst hW
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U a
  let ρ : Γ(X, U) →+* Γ(X, X.affineBasicOpen a) := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  have := hq.1
  have hPW : ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap ρ =
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := pointCorr_comap_primeIdealOf U a x hxU hxW
  have hcomm : φ.comp (algebraMap Γ(X, U) (st.affine U).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen a) (st.affine (X.affineBasicOpen a)).algebra).comp ρ :=
    pointCorr_phi_algebraMap st U a φ hφ
  letI : Algebra Γ(X, U) Γ(X, X.affineBasicOpen a) := ρ.toAlgebra
  have hlocR : IsLocalization.Away a Γ(X, X.affineBasicOpen a) :=
    (U.2 : IsAffineOpen U.1).isLocalization_basicOpen a
  have hu : algebraMap Γ(X, U) (st.affine U).algebra a ∉ q := by
    intro h
    have h1 : a ∈ q.comap (algebraMap Γ(X, U) (st.affine U).algebra) := h
    rw [hqx, ← hPW] at h1
    have hunit : IsUnit (ρ a) := IsLocalization.Away.algebraMap_isUnit a
    exact ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 hunit)
  letI := φ.toAlgebra
  haveI := hloc
  have hdisj : Disjoint (Submonoid.powers (algebraMap Γ(X, U) (st.affine U).algebra a) :
      Set (st.affine U).algebra) (q : Set (st.affine U).algebra) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hu (hq.1.mem_of_pow_mem n hn)
  have hq'p : (q.map φ).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ q hq.1 hdisj
  have hcomap : (q.map φ).comap φ = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) _ hq.1 hdisj
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization (st.affine U).algebra_isGraded
    (st.affine (X.affineBasicOpen a)).algebra_isGraded ρ φ hφ a hloc (q.map φ)
  rw [hcomap] at hdeg hhom
  have hpt : (st.affine (X.affineBasicOpen a)).IsPoint (q.map φ) := by
    refine ⟨hq'p, hhom.2 hq.2.1, ?_⟩
    show st.lam ∈ degreeSet (q.map φ)
    rw [← hdeg]
    exact hq.2.2
  refine ⟨q.map φ, hpt, ?_, hdeg.symm,
    fun K _ f => pointCorr_comap f st U a φ hφ hloc (q.map φ) hq'p q hq.1 hcomap.symm⟩
  have h1 : ((q.map φ).comap (algebraMap Γ(X, X.affineBasicOpen a)
      (st.affine (X.affineBasicOpen a)).algebra)).comap (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a)) =
      ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap
        (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a)) := by
    change ((q.map φ).comap (algebraMap Γ(X, X.affineBasicOpen a)
      (st.affine (X.affineBasicOpen a)).algebra)).comap ρ = _
    rw [Ideal.comap_comap, ← hcomm, ← Ideal.comap_comap, hcomap, hqx]
    exact hPW.symm
  have h2 := congrArg (Ideal.map (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a))) h1
  rwa [IsLocalization.map_under (Submonoid.powers a), IsLocalization.map_under (Submonoid.powers a)] at h2

end

theorem Stage.exists_point_of_mem_inter {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (st : Stage X) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ (q' : Ideal (st.affine V).algebra) (hq' : (st.affine V).IsPoint q'),
      q'.comap (algebraMap Γ(X, V) (st.affine V).algebra) = (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal ∧
      degreeSet q' = degreeSet q ∧
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
      haveI := hq.1
      haveI := hq'.1
      ∃ φ : Localization.AtPrime q ≃ₐ[k] Localization.AtPrime q', ∀ j,
        φ (algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j)) =
          algebraMap (st.affine V).algebra (Localization.AtPrime q') ((st.affine V).tauElem j) := by
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hxU, hxV⟩
  have hW : X.affineBasicOpen a = X.affineBasicOpen b := Subtype.ext hab
  obtain ⟨q1, hq1, hq1x, -, c1⟩ := pointCorr_to_basicOpen st U a _ rfl x hxU hxa q hq hqx
  obtain ⟨q2, hq2, hq2x, -, c2⟩ := pointCorr_of_basicOpen st V b _ hW x hxV hxa q1 hq1 hq1x
  have c := pointCorr_trans (c1 k f) (pointCorr_symm (c2 k f))
  exact ⟨q2, hq2, hq2x, c.1, c.2⟩

theorem Stage.exists_mem_of_isPoint {X : Scheme.{u}} (st : Stage X) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q) :
    ∃ x : U.1, q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf x).asIdeal := by
  have := hq.1
  have hU : IsAffineOpen U.1 := U.2
  let P : PrimeSpectrum Γ(X, U) :=
    ⟨q.comap (algebraMap Γ(X, U) (st.affine U).algebra), inferInstance⟩
  let P' : Spec Γ(X, U) := P
  have hmem : hU.fromSpec P' ∈ U.1 := by
    have h := Set.mem_range_self (f := hU.fromSpec) P'
    rw [hU.range_fromSpec] at h
    exact h
  refine ⟨⟨hU.fromSpec P', hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec := hU.fromSpec.isOpenEmbedding.injective
  have h2 : hU.primeIdealOf ⟨hU.fromSpec P', hmem⟩ = P' :=
    hinj (hU.fromSpec_primeIdealOf ⟨hU.fromSpec P', hmem⟩)
  change _ = (hU.primeIdealOf ⟨hU.fromSpec P', hmem⟩).asIdeal
  rw [h2]

private theorem ringKrullDimLocalization_coeff_mul {x y : Laurent R r} {l m : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (hy : y.IsHomogeneousOfDegree m) :
    (x * y).coeff (l + m) = x.coeff l * y.coeff m := by
  conv_lhs => rw [eq_monomial_of_isHomogeneousOfDegree hx, eq_monomial_of_isHomogeneousOfDegree hy]
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single]

private theorem ringKrullDimLocalization_one :
    (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem ringKrullDimLocalization_pow {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (n : ℕ) : (x ^ n).IsHomogeneousOfDegree (n • l) := by
  induction n with
  | zero => simpa using ringKrullDimLocalization_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact isHomogeneousOfDegree_mul ih hx

private theorem ringKrullDimLocalization_prod {ι : Type*} (s : Finset ι) (x : ι → Laurent R r)
    (l : ι → Fin r → ℤ) (h : ∀ i ∈ s, (x i).IsHomogeneousOfDegree (l i)) :
    (∏ i ∈ s, x i).IsHomogeneousOfDegree (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ringKrullDimLocalization_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isHomogeneousOfDegree_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private theorem ringKrullDimLocalization_eq_zero_of_aeval_mem (k : Type*) [Field k] [Algebra k R]
    {S : Subalgebra R (Laurent R r)} (q : Ideal S) [q.IsPrime] (hq : IsHomogeneousIdealOf q)
    {n : ℕ} (u : Fin n → S) (v : Fin n → Fin r → ℤ)
    (hu : ∀ i, (u i : Laurent R r).IsHomogeneousOfDegree (v i)) (huq : ∀ i, u i ∉ q)
    (hv : ∀ α β : Fin n →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β)
    (P : MvPolynomial (Fin n) k) (hP : MvPolynomial.aeval u P ∈ q) : P = 0 := by
  classical
  let deg : (Fin n →₀ ℕ) → Fin r → ℤ := fun α => ∑ i, α i • v i
  let w : (Fin n →₀ ℕ) → S := fun α => ∏ i, u i ^ α i
  have hwh : ∀ α, (w α : Laurent R r).IsHomogeneousOfDegree (deg α) := by
    intro α
    have : ((w α : S) : Laurent R r) = ∏ i, (u i : Laurent R r) ^ α i := by
      simp only [w]; push_cast; rfl
    rw [this]
    exact ringKrullDimLocalization_prod _ _ _ fun i _ => ringKrullDimLocalization_pow (hu i) _
  have hwq : ∀ α, w α ∉ q := by
    intro α hα
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 hα
    exact huq i (Ideal.IsPrime.mem_of_pow_mem ‹_› _ hi)
  have hsum : MvPolynomial.aeval u P = ∑ α ∈ P.support, P.coeff α • w α := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Algebra.smul_def, w]
  ext β
  by_contra hne
  simp only [MvPolynomial.coeff_zero_apply] at hne
  have hβ : β ∈ P.support := MvPolynomial.mem_support_iff.2 hne
  have hcoeff : ((MvPolynomial.aeval u P : S) : Laurent R r).coeff (deg β) =
      P.coeff β • (w β : Laurent R r).coeff (deg β) := by
    rw [hsum]
    push_cast
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single β]
    · rfl
    · intro α _ hαβ
      rw [AddMonoidAlgebra.coeff_smul_apply, hwh α _ (fun h => hαβ (hv α β h.symm))]
      simp
    · intro h
      exact absurd hβ h
  have hcomp : Laurent.component ((MvPolynomial.aeval u P : S) : Laurent R r) (deg β) =
      ((P.coeff β • w β : S) : Laurent R r) := by
    rw [Laurent.component, hcoeff]
    conv_rhs => rw [show ((P.coeff β • w β : S) : Laurent R r) = P.coeff β • (w β : Laurent R r) from rfl,
      eq_monomial_of_isHomogeneousOfDegree (hwh β)]
    simp [Laurent.monomial, AddMonoidAlgebra.smul_single]
  have hmemS : Laurent.component ((MvPolynomial.aeval u P : S) : Laurent R r) (deg β) ∈ S :=
    hcomp ▸ (P.coeff β • w β).2
  have h1 := hq _ hP (deg β) hmemS
  have h2 : P.coeff β • w β ∈ q := by
    convert h1 using 1
    exact Subtype.ext hcomp.symm
  apply hwq β
  have h3 := q.smul_of_tower_mem (P.coeff β)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3

private theorem ringKrullDimLocalization_isDomain_away {c : R} (P : Ideal R) [P.IsPrime]
    (hcP : c ∉ P) (hc : ∀ y ∈ P, c * y = 0) : IsDomain (Localization.Away c) := by
  have hnt : Nontrivial (Localization.Away c) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h' : algebraMap R (Localization.Away c) 1 = 0 := by simpa using h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers c) (Localization.Away c) 1).1 h'
    simp only [mul_one] at hn
    exact hcP (Ideal.IsPrime.mem_of_pow_mem ‹_› n (hn ▸ P.zero_mem))
  have hnzd : NoZeroDivisors (Localization.Away c) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) a
    obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
    have hmem : c ^ n * (x * y) ∈ P := by
      rw [hn]
      exact P.zero_mem
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› n h) hcP
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with hx | hy
      · left
        rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨c, 1, pow_one c⟩, hc x hx⟩
      · right
        rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨c, 1, pow_one c⟩, hc y hy⟩
  exact NoZeroDivisors.to_isDomain _

private theorem ringKrullDimLocalization_ringKrullDim_localization_le (M : Submonoid R) :
    ringKrullDim (Localization M) ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R (Localization M))) ?_
  intro a b hab
  have hmono : PrimeSpectrum.comap (algebraMap R (Localization M)) a ≤
      PrimeSpectrum.comap (algebraMap R (Localization M)) b := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    exact Ideal.comap_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hab.le)
  refine lt_of_le_of_ne hmono fun h => hab.ne ?_
  exact PrimeSpectrum.localization_comap_injective (Localization M) M h

private theorem ringKrullDimLocalization_trdeg_le (k D : Type*) [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra.FiniteType k D] {n : ℕ} (hD : ringKrullDim D ≤ n) :
    Algebra.trdeg k D ≤ n := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k D
  have hfin : (Cardinal.mk s) < Cardinal.aleph0 := by
    rw [hs.cardinalMk_eq_trdeg]
    exact trdeg_lt_aleph0_of_finiteType
  have : Finite s := Cardinal.lt_aleph0_iff_finite.1 hfin
  have := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  have hind : AlgebraicIndependent k ((Subtype.val : s → D) ∘ e) := hs.1.comp e e.injective
  have h1 := le_ringKrullDim_of_algebraicIndependent (k := k) _ hind
  have h2 : (Fintype.card s : WithBot ℕ∞) ≤ n := h1.trans hD
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast h2

private theorem ringKrullDimLocalization_single_mem_adjoin (D : Type*) [CommRing D]
    {m : Fin r → ℤ} (hm : 0 ≤ m) (a : D) :
    (AddMonoidAlgebra.single m a : Laurent D r) ∈
      Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) := by
  classical
  have hprod : ∀ s : Finset (Fin r), (∏ j ∈ s, (Laurent.tau j : Laurent D r) ^ (m j).toNat) =
      AddMonoidAlgebra.single (∑ j ∈ s, (m j).toNat • Pi.single j (1 : ℤ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Laurent.tau, Laurent.monomial,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  have hsum : (∑ j, (m j).toNat • Pi.single j (1 : ℤ)) = m := by
    funext i
    simpa [Finset.sum_apply, Pi.single_apply] using hm i
  have heq : (AddMonoidAlgebra.single m a : Laurent D r) =
      a • ∏ j, (Laurent.tau j : Laurent D r) ^ (m j).toNat := by
    rw [hprod, hsum, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [heq]
  refine Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _) _
  exact Algebra.subset_adjoin ⟨j, rfl⟩

private theorem ringKrullDimLocalization_exists_mul_mem (D : Type*) [CommRing D] (x : Laurent D r) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → x * AddMonoidAlgebra.single (fun _ => (N' : ℤ)) 1 ∈
      Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨N1, h1⟩ := hf
    obtain ⟨N2, h2⟩ := hg
    exact ⟨max N1 N2, fun N' hN' => by
      rw [add_mul]
      exact add_mem (h1 N' (le_of_max_le_left hN')) (h2 N' (le_of_max_le_right hN'))⟩
  | single m b =>
    refine ⟨∑ j, (m j).natAbs, fun N' hN' => ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    apply ringKrullDimLocalization_single_mem_adjoin
    intro j
    have h1 : (m j).natAbs ≤ N' :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((m i).natAbs)) (Finset.mem_univ j)).trans hN'
    simp only [Pi.add_apply, Pi.zero_apply]
    omega

private theorem ringKrullDimLocalization_isAlgebraic (D : Type*) [CommRing D] [Nontrivial D] :
    Algebra.IsAlgebraic (Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))))
      (Laurent D r) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨N, hN⟩ := ringKrullDimLocalization_exists_mul_mem D x
  let t : Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) :=
    ⟨AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1,
      ringKrullDimLocalization_single_mem_adjoin D (fun _ => by simp) 1⟩
  let y : Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) :=
    ⟨x * AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1, hN N le_rfl⟩
  refine ⟨Polynomial.C t * Polynomial.X - Polynomial.C y, fun h => ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_true,
      Polynomial.coeff_zero] at h1
    have h2 := congrArg Subtype.val h1
    simp [t] at h2
  · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    exact sub_eq_zero.2 (mul_comm _ _)

private theorem ringKrullDimLocalization_trdeg_laurent_le (k D : Type*) [Field k] [CommRing D]
    [IsDomain D] [Algebra k D] :
    Algebra.trdeg k (Laurent D r) ≤ Algebra.trdeg k D + r := by
  have : FaithfulSMul k D :=
    (faithfulSMul_iff_algebraMap_injective k D).2 (algebraMap k D).injective
  have : FaithfulSMul D (Laurent D r) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => ?_
    have := congrArg (fun z : Laurent D r => z.coeff 0) h
    simpa using this
  rw [← trdeg_add_eq k D (A := Laurent D r)]
  gcongr
  have := ringKrullDimLocalization_isAlgebraic (r := r) D
  calc Algebra.trdeg D (Laurent D r)
      ≤ Cardinal.mk (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk D _
    _ ≤ r := by
      have := Cardinal.mk_range_le_lift (f := fun j : Fin r => (Laurent.tau j : Laurent D r))
      simpa using this

private theorem ringKrullDimLocalization_exists_units (st : AffineStage R r) (h2 : st.S2)
    (q : Ideal st.algebra) [q.IsPrime] (hgood : st.lam ∈ degreeSet q) :
    ∃ (u : Fin r → st.algebra) (v : Fin r → Fin r → ℤ),
      (∀ i, (u i : Laurent R r).IsHomogeneousOfDegree (v i)) ∧ (∀ i, u i ∉ q) ∧
        ∀ α β : Fin r →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β := by
  classical
  have hS2 := (h2 q inferInstance).1 hgood
  choose c M hc hcM using fun j : Fin r => hS2 (Pi.single j 1)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 st.lam_ne
  let Mf : Fin r → ℤ := fun i => if i = i0 then 1 else (M i : ℤ)
  let cf : Fin r → ℤ := fun i => if i = i0 then 0 else (c i : ℤ)
  let v : Fin r → Fin r → ℤ := fun i => Mf i • st.lam + Pi.single i (cf i)
  have hvmem : ∀ i, v i ∈ degreeSet q := by
    intro i
    by_cases hi : i = i0
    · have : v i = st.lam := by simp [v, Mf, cf, hi]
      rw [this]
      exact hgood
    · have : v i = (M i : ℤ) • st.lam + (c i : ℤ) • Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [v, Mf, cf, hi]
        · simp [v, Mf, cf, hi, hj]
      rw [this]
      exact hcM i
  choose u hu huq using hvmem
  have hvind : ∀ a : Fin r → ℤ, ∑ i, a i • v i = 0 → ∀ i, a i = 0 := by
    intro a ha
    have hcoord : ∀ j, (∑ i, a i * Mf i) * st.lam j + a j * cf j = 0 := by
      intro j
      have := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, Pi.zero_apply,
        mul_add, Finset.sum_add_distrib] at this
      rw [← this, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
    have hS0 : ∑ i, a i * Mf i = 0 := by
      have := hcoord i0
      simp only [cf, if_true, mul_zero, add_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hi0
    have hj : ∀ j, j ≠ i0 → a j = 0 := by
      intro j hj
      have := hcoord j
      rw [hS0, zero_mul, zero_add] at this
      simp only [cf, if_neg hj] at this
      have hcj : (c j : ℤ) ≠ 0 := by
        have := hc j
        omega
      exact (mul_eq_zero.1 this).resolve_right hcj
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [Finset.sum_eq_single i] at hS0
      · simpa [Mf] using hS0
      · intro b _ hb
        rw [hj b hb, zero_mul]
      · simp
    · exact hj i hi
  have hv : ∀ α β : Fin r →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β := by
    intro α β h
    have h0 := hvind (fun i => (α i : ℤ) - β i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      rw [h, sub_self])
    ext i
    have := h0 i
    omega
  exact ⟨u, v, hu, huq, hv⟩

private theorem ringKrullDimLocalization_exists_embedding (k : Type*) [CommRing k] [Algebra k R]
    {S : Subalgebra R (Laurent R r)} (h : S) (dh : Fin r → ℤ) (c0 : R)
    (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0) :
    ∃ ι : Localization.Away h →ₐ[k] Laurent (Localization.Away c0) r, Function.Injective ι := by
  classical

  let ψ : S →+* Laurent (Localization.Away c0) r :=
    (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R (Localization.Away c0))).comp
      S.val.toRingHom
  have hψx : ∀ (x : S) m, (ψ x).coeff m =
      algebraMap R (Localization.Away c0) ((x : Laurent R r).coeff m) := by
    intro x m
    simp [ψ]
  have hψh : ψ h = AddMonoidAlgebra.single dh (algebraMap R (Localization.Away c0) c0) := by
    simp only [ψ, RingHom.comp_apply]
    rw [show S.val.toRingHom h = (h : Laurent R r) from rfl, hhmono]
    exact AddMonoidAlgebra.mapRingHom_single _ _ _
  have hunit0 : IsUnit (algebraMap R (Localization.Away c0) c0) :=
    IsLocalization.Away.algebraMap_isUnit c0
  have hψunit : IsUnit (ψ h) := by
    rw [hψh]
    refine IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (-dh) (hunit0.unit⁻¹ : (Localization.Away c0)ˣ)) ?_
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, IsUnit.mul_val_inv,
      AddMonoidAlgebra.one_def]
  have hker : ∀ x : S, ψ x = 0 → ∃ N : ℕ, h ^ N * x = 0 := by
    intro x hx
    have hm : ∀ m, ∃ N : ℕ, c0 ^ N * (x : Laurent R r).coeff m = 0 := by
      intro m
      have h0 : algebraMap R (Localization.Away c0) ((x : Laurent R r).coeff m) = 0 := by
        rw [← hψx, hx]
        simp
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers c0) _ _).1 h0
      exact ⟨N, hN⟩
    choose f hf using hm
    obtain ⟨N, hNdef⟩ : ∃ N, N = (x : Laurent R r).coeff.support.sup f := ⟨_, rfl⟩
    refine ⟨N, Subtype.ext ?_⟩
    have hall : ∀ m, c0 ^ N * (x : Laurent R r).coeff m = 0 := by
      intro m
      by_cases hmem : m ∈ (x : Laurent R r).coeff.support
      · have hle : f m ≤ N := hNdef ▸ Finset.le_sup hmem
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hf m, mul_zero]
      · rw [Finsupp.notMem_support_iff.1 hmem, mul_zero]
    show (h : Laurent R r) ^ N * (x : Laurent R r) = 0
    rw [hhmono, AddMonoidAlgebra.single_pow, ← AddMonoidAlgebra.coeff_inj]
    ext m
    simp [AddMonoidAlgebra.coeff_single_mul_apply, hall]

  let ψk : S →ₐ[k] Laurent (Localization.Away c0) r :=
    { ψ with
      commutes' := fun a => by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext m
        change (ψ (algebraMap k S a)).coeff m = _
        rw [hψx, show ((algebraMap k S a : S) : Laurent R r) =
          algebraMap k (Laurent R r) a from rfl]
        simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          IsScalarTower.algebraMap_apply k R (Localization.Away c0), AddMonoidAlgebra.coeff_single]
        rcases eq_or_ne m 0 with rfl | hm
        · simp only [Finsupp.single_eq_same]
        · simp only [Finsupp.single_apply, if_neg (Ne.symm hm), map_zero] }
  let ι : Localization.Away h →ₐ[k] Laurent (Localization.Away c0) r :=
    IsLocalization.Away.liftAlgHom (A := k) (f := ψk) h hψunit
  have hιalg : ∀ x, ι (algebraMap S (Localization.Away h) x) = ψ x := fun x => by
    simp [ι, IsLocalization.Away.liftAlgHom_apply, ψk]
  clear_value ι
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) z
    have hs : IsUnit (algebraMap S (Localization.Away h) (s : S)) :=
      IsLocalization.map_units _ s
    have e : IsLocalization.mk' (Localization.Away h) x s *
        algebraMap S (Localization.Away h) (s : S) =
          algebraMap S (Localization.Away h) x := IsLocalization.mk'_spec _ x s
    have hx : ψ x = 0 := by
      rw [← hιalg, ← e, map_mul, hz, zero_mul]
    obtain ⟨N, hN⟩ := hker x hx
    have hx0 : algebraMap S (Localization.Away h) x = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers h) _ x).2 ⟨⟨h ^ N, N, rfl⟩, hN⟩
    rw [hx0] at e
    exact hs.mul_left_eq_zero.1 e
  exact ⟨ι, hιinj⟩

private theorem ringKrullDimLocalization_isDomain {S : Subalgebra R (Laurent R r)} (h : S)
    (dh : Fin r → ℤ) (c0 : R) (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0)
    (P : Ideal R) [P.IsPrime] (hc0nP : c0 ∉ P) (hc0P : ∀ y ∈ P, c0 * y = 0) :
    IsDomain (Localization.Away h) := by
  have := ringKrullDimLocalization_isDomain_away P hc0nP hc0P
  obtain ⟨ι, hι⟩ := ringKrullDimLocalization_exists_embedding R h dh c0 hhmono
  exact Function.Injective.isDomain (ι : Localization.Away h →+* Laurent (Localization.Away c0) r) hι

private theorem ringKrullDimLocalization_ringKrullDim_away_le (k : Type*) [Field k] [Algebra k R]
    [Algebra.FiniteType k R] {S : Subalgebra R (Laurent R r)} [Algebra.FiniteType k S] (h : S)
    (dh : Fin r → ℤ) (c0 : R) (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0)
    (P : Ideal R) [P.IsPrime] (hc0nP : c0 ∉ P) (hc0P : ∀ y ∈ P, c0 * y = 0) {n : ℕ}
    (hn : ringKrullDim R = n) :
    ringKrullDim (Localization.Away h) ≤ ((n + r : ℕ) : WithBot ℕ∞) := by
  have hDdom : IsDomain (Localization.Away c0) := ringKrullDimLocalization_isDomain_away P hc0nP hc0P
  have : Monoid.FG (Submonoid.powers c0) :=
    (Monoid.fg_iff_submonoid_fg _).2 (Submonoid.powers_fg c0)
  have hDft : Algebra.FiniteType k (Localization.Away c0) :=
    Algebra.FiniteType.trans (S := R) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers c0) (Localization.Away c0))
  have hDdim : ringKrullDim (Localization.Away c0) ≤ n :=
    (ringKrullDimLocalization_ringKrullDim_localization_le _).trans hn.le
  have hDtr : Algebra.trdeg k (Localization.Away c0) ≤ n :=
    ringKrullDimLocalization_trdeg_le k (Localization.Away c0) hDdim
  have hCdom := ringKrullDimLocalization_isDomain h dh c0 hhmono P hc0nP hc0P
  have : Monoid.FG (Submonoid.powers h) := (Monoid.fg_iff_submonoid_fg _).2 (Submonoid.powers_fg h)
  have hCft : Algebra.FiniteType k (Localization.Away h) :=
    Algebra.FiniteType.trans (S := S) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers h) _)
  obtain ⟨ι, hιinj⟩ := ringKrullDimLocalization_exists_embedding k h dh c0 hhmono
  refine ringKrullDim_le_of_algebraicIndependent (k := k) (n + r) fun s hs => ?_
  have hs' := hs.map' (f := ι) hιinj
  have hcard := hs'.cardinalMk_le_trdeg
  have htr := ringKrullDimLocalization_trdeg_laurent_le (r := r) k (Localization.Away c0)
  have hfin : Cardinal.mk s ≤ ((n + r : ℕ) : Cardinal) := by
    calc Cardinal.mk s
        ≤ Algebra.trdeg k (Laurent (Localization.Away c0) r) := hcard
      _ ≤ Algebra.trdeg k (Localization.Away c0) + r := htr
      _ ≤ (n : Cardinal) + r := by gcongr
      _ = ((n + r : ℕ) : Cardinal) := (Nat.cast_add n r).symm
  rw [Cardinal.mk_coe_finset] at hfin
  exact Nat.cast_le.1 hfin

private theorem ringKrullDimLocalization_height_le (k C : Type*) [Field k] [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.FiniteType k C] (Q : Ideal C) [Q.IsPrime] {n r : ℕ}
    (hB : (r : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q))
    (hC : ringKrullDim C ≤ ((n + r : ℕ) : WithBot ℕ∞)) :
    (Q.height : WithBot ℕ∞) ≤ n := by
  have hA := height_add_ringKrullDim_quotient_le (C := C) Q
  have hle : (Q.height : WithBot ℕ∞) + (r : WithBot ℕ∞) ≤ ((n + r : ℕ) : WithBot ℕ∞) :=
    (add_le_add le_rfl hB).trans (hA.trans hC)
  generalize Q.height = H at hle ⊢
  induction H using ENat.recTopCoe with
  | top =>
    exfalso
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) + (r : WithBot ℕ∞) = ⊤ := by
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
      rfl
    rw [this] at hle
    have hlt : ((n + r : ℕ) : WithBot ℕ∞) < ⊤ := by
      rw [← WithBot.coe_natCast, ← WithBot.coe_top, WithBot.coe_lt_coe]
      exact ENat.natCast_lt_top _
    exact absurd hle (not_le.2 hlt)
  | coe m =>
    have h' : ((m + r : ℕ) : WithBot ℕ∞) ≤ ((n + r : ℕ) : WithBot ℕ∞) := by
      push_cast
      exact hle
    have h'' : m + r ≤ n + r := by exact_mod_cast h'
    exact_mod_cast (by omega : m ≤ n)

namespace AffineStage

variable (st : AffineStage R r)

theorem isGoodPrime_iff (h2 : st.S2) (Q : Ideal st.algebra) [Q.IsPrime] :
    (IsGoodPrime st.lam Q ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) • st.lam ∈ degreeSet Q) ∧
      (IsGoodPrime st.lam Q ↔ ∀ n : ℕ, 1 ≤ n → (n : ℤ) • st.lam ∈ degreeSet Q) := by
  have hall : IsGoodPrime st.lam Q → ∀ n : ℕ, 1 ≤ n → (n : ℤ) • st.lam ∈ degreeSet Q := by
    intro hg n _
    have h : n • st.lam ∈ degreeMonoid Q := AddSubmonoid.nsmul_mem _ hg n
    rw [natCast_zsmul]
    exact h
  have hex : (∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) • st.lam ∈ degreeSet Q) → IsGoodPrime st.lam Q := by
    rintro ⟨n, hn, hmem⟩
    by_contra hbad
    obtain ⟨φ, hφ, hlam⟩ := (h2 Q inferInstance).2 hbad
    have h1 := hφ _ hmem
    rw [map_zsmul, smul_eq_mul] at h1
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  exact ⟨⟨fun h => ⟨1, le_rfl, hall h 1 le_rfl⟩, hex⟩, ⟨hall, fun h => hex ⟨1, le_rfl, h 1 le_rfl⟩⟩⟩

theorem degreeGroup_index_ne_zero (h2 : st.S2) (q : Ideal st.algebra) (hq : st.IsPoint q) :
    (degreeGroup q).index ≠ 0 := by
  classical
  have := hq.1
  have hgood : IsGoodPrime st.lam q := hq.2.2
  have hstep : ∀ j : Fin r, ∃ c : ℕ, 1 ≤ c ∧
      (c : ℤ) • (Pi.single j 1 : Fin r → ℤ) ∈ degreeGroup q := by
    intro j
    obtain ⟨c, M, hc, hmem⟩ := (h2 q hq.1).1 hgood (Pi.single j 1)
    refine ⟨c, hc, ?_⟩
    have h1 : (M : ℤ) • st.lam + (c : ℤ) • (Pi.single j 1 : Fin r → ℤ) ∈ degreeGroup q :=
      AddSubgroup.subset_closure hmem
    have h2' : (M : ℤ) • st.lam ∈ degreeGroup q :=
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hgood) _
    have h3 := AddSubgroup.sub_mem _ h1 h2'
    rwa [add_sub_cancel_left] at h3
  choose c hc hcmem using hstep
  set n : ℕ := ∏ j, c j with hn
  have hnpos : 0 < n := Finset.prod_pos fun j _ => hc j
  have hsmul : ∀ δ : Fin r → ℤ, (n : ℤ) • δ ∈ degreeGroup q := by
    intro δ
    have hδ : δ = ∑ j, δ j • (Pi.single j 1 : Fin r → ℤ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hδ, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    obtain ⟨m, hm⟩ : c j ∣ n := Finset.dvd_prod_of_mem c (Finset.mem_univ j)
    rw [smul_comm, hm, Nat.cast_mul, mul_comm, mul_smul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (hcmem j) _) _
  have hfin : Finite ((Fin r → ℤ) ⧸ degreeGroup q) := by
    let f : (Fin r → Fin n) → (Fin r → ℤ) ⧸ degreeGroup q :=
      fun a => QuotientAddGroup.mk (fun j => ((a j : ℕ) : ℤ))
    refine Finite.of_surjective f ?_
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H δ =>
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hnpos' : (0 : ℤ) < n := by exact_mod_cast hnpos
    refine ⟨fun j => ⟨(δ j % n).toNat, ?_⟩, ?_⟩
    · have h0 := Int.emod_nonneg (δ j) hn0
      have h1 := Int.emod_lt_of_pos (δ j) hnpos'
      omega
    · apply (QuotientAddGroup.eq).2
      convert hsmul (fun j => δ j / n) using 1
      ext j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have h0 := Int.emod_nonneg (δ j) hn0
      rw [Int.toNat_of_nonneg h0]
      have := Int.emod_def (δ j) n
      linarith
  exact AddSubgroup.index_ne_zero_of_finite

theorem isDomain_localization (h3 : st.S3) (Q : Ideal st.algebra) [Q.IsPrime]
    (hQ : IsGoodPrime st.lam Q) : IsDomain (Localization.AtPrime Q) := by
  classical
  obtain ⟨l, g, hg, hgQ, P, hP, hann⟩ := h3 Q inferInstance hQ
  have hPp : P.IsPrime := hP.1.1
  let ψ : st.algebra →+* Laurent (R ⧸ P) r :=
    (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Ideal.Quotient.mk P)).comp st.algebra.val
  have hψ : ∀ z : st.algebra, ψ z = 0 → g * z = 0 := by
    intro z hz
    have hcoef : ∀ m, (z : Laurent R r).coeff m ∈ P := by
      intro m
      have h := congrArg (fun w : Laurent (R ⧸ P) r => w.coeff m) hz
      simp only [ψ, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
      exact Ideal.Quotient.eq_zero_iff_mem.1 h
    apply Subtype.ext
    rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, eq_monomial_of_isHomogeneousOfDegree hg,
      Laurent.monomial, ← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hann _ (hcoef _)
  have hnzd : NoZeroDivisors (Localization.AtPrime Q) := by
    constructor
    intro a b hab
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl a
    obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨⟨u, hu⟩, hux⟩ := hab
    have hux' : u * (x * y) = 0 := hux
    have h0 : ψ u * ψ x * ψ y = 0 := by
      rw [mul_assoc, ← map_mul, ← map_mul, hux', map_zero]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exfalso
        have h1 : g * u ∈ Q := (hψ u h0) ▸ Q.zero_mem
        rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h | h
        exacts [hgQ h, hu h]
      · left
        rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨g, hgQ⟩, hψ x h0⟩
    · right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨g, hgQ⟩, hψ y h0⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_isUnit_aeval {k : Type*} [Field k] [Algebra k R] (h2 : st.S2) (q : Ideal st.algebra)
    [q.IsPrime] (hq : st.IsPoint q) :
    ∃ s : Localization.AtPrime q, ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g) := by
  classical
  obtain ⟨u, hu, huq⟩ := hq.2.2
  refine ⟨algebraMap st.algebra (Localization.AtPrime q) u, fun g hg => ?_⟩
  rw [Polynomial.aeval_algebraMap_apply]
  have hinj : ∀ i j : ℕ, i • st.lam = j • st.lam → i = j := by
    intro i j h
    obtain ⟨c, hc⟩ : ∃ c, st.lam c ≠ 0 := by
      by_contra hh
      push Not at hh
      exact st.lam_ne (funext hh)
    have h' := congrFun h c
    simp only [Pi.smul_apply, nsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ hc h'
  set a := (u : Laurent R r).coeff st.lam with ha
  have hu' : (u : Laurent R r) = AddMonoidAlgebra.single st.lam a :=
    eq_monomial_of_isHomogeneousOfDegree hu
  have hcoe : ((Polynomial.aeval u g : st.algebra) : Laurent R r) =
      Polynomial.aeval (u : Laurent R r) g := by
    have := Polynomial.aeval_algHom_apply ((st.algebra.val).restrictScalars k) u g
    simpa using this.symm
  set N := g.natDegree
  have hcoef : (Polynomial.aeval (u : Laurent R r) g).coeff (N • st.lam) = g.coeff N • a ^ N := by
    rw [Polynomial.aeval_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      Finset.sum_eq_single N]
    · rw [AddMonoidAlgebra.coeff_smul_apply, hu', AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
    · intro i _ hi
      rw [AddMonoidAlgebra.coeff_smul_apply, hu', AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun h => hi (hinj _ _ h)), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self N)) h
  have hnot : Polynomial.aeval u g ∉ q := by
    intro hmem
    have hcomp := hq.2.1 _ hmem (N • st.lam)
      (st.algebra_isGraded _ (Polynomial.aeval u g).2 (N • st.lam))
    have heq : (⟨_, st.algebra_isGraded _ (Polynomial.aeval u g).2 (N • st.lam)⟩ : st.algebra) =
        algebraMap k st.algebra (g.coeff N) * u ^ N := by
      apply Subtype.ext
      show Laurent.monomial (N • st.lam)
        (((Polynomial.aeval u g : st.algebra) : Laurent R r).coeff (N • st.lam)) = _
      rw [hcoe, hcoef, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hu', AddMonoidAlgebra.single_pow,
        Subalgebra.coe_algebraMap, ← Algebra.smul_def, AddMonoidAlgebra.smul_single, Laurent.monomial]
    rw [heq] at hcomp
    have hunit : IsUnit (algebraMap k st.algebra (g.coeff N)) :=
      (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.2 hg)).map _
    have := (Ideal.unit_mul_mem_iff_mem q hunit).1 hcomp
    exact huq (Ideal.IsPrime.mem_of_pow_mem ‹_› N this)
  exact IsLocalization.map_units (Localization.AtPrime q) (⟨Polynomial.aeval u g, hnot⟩ : q.primeCompl)

theorem essFiniteType_localization {k : Type*} [Field k] [Algebra k R] [Algebra.FiniteType k R]
    (h1 : st.S1) (Q : Ideal st.algebra) [Q.IsPrime] :
    Algebra.EssFiniteType k (Localization.AtPrime Q) := by
  have : Algebra.FiniteType R st.algebra := ⟨(Subalgebra.fg_top _).2 h1⟩
  have : Algebra.FiniteType k st.algebra := Algebra.FiniteType.trans (S := R) inferInstance this
  infer_instance

theorem ringKrullDim_localization_le {k : Type*} [Field k] [Algebra k R] [Algebra.FiniteType k R]
    (h1 : st.S1) (h2 : st.S2) (h3 : st.S3) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) :
    ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim R := by
  classical
  have hSnt : Nontrivial st.algebra := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact ‹q.IsPrime›.ne_top (Subsingleton.elim _ _)
  have : Nontrivial R := (algebraMap R st.algebra).domain_nontrivial
  by_cases htop : ringKrullDim R = ⊤
  · rw [htop]
    exact le_top
  have hbot : ringKrullDim R ≠ ⊥ := fun h => by
    have := ringKrullDim_nonneg_of_nontrivial (R := R)
    rw [h] at this
    simp at this
  obtain ⟨m0, hm0⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hm0top : m0 ≠ ⊤ := by
    rintro rfl
    exact htop hm0.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hm0top
  have hn : ringKrullDim R = (n : WithBot ℕ∞) := hm0.symm

  have hhom : IsHomogeneousIdealOf q := hq.2.1
  have hgood : st.lam ∈ degreeSet q := hq.2.2
  obtain ⟨l0, g, hg, hgq, P, hPmin, hgP⟩ := h3 q inferInstance hgood
  have hPprime : P.IsPrime := hPmin.1.1
  obtain ⟨u, v, hu, huq, hv⟩ := ringKrullDimLocalization_exists_units st h2 q hgood

  obtain ⟨w, hwdef⟩ : ∃ w : st.algebra, w = ∏ i, u i := ⟨_, rfl⟩
  obtain ⟨dw, hdwdef⟩ : ∃ dw : Fin r → ℤ, dw = ∑ i, v i := ⟨_, rfl⟩
  have hw : (w : Laurent R r).IsHomogeneousOfDegree dw := by
    have : ((w : st.algebra) : Laurent R r) = ∏ i, (u i : Laurent R r) := by
      rw [hwdef]
      push_cast
      rfl
    rw [this, hdwdef]
    exact ringKrullDimLocalization_prod _ _ _ fun i _ => hu i
  have hwq : w ∉ q := fun hmem => by
    rw [hwdef] at hmem
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 hmem
    exact huq i hi
  obtain ⟨h, hhdef⟩ : ∃ h : st.algebra, h = g * w := ⟨_, rfl⟩
  obtain ⟨dh, hdhdef⟩ : ∃ dh : Fin r → ℤ, dh = l0 + dw := ⟨_, rfl⟩
  have hh : (h : Laurent R r).IsHomogeneousOfDegree dh := by
    rw [hhdef, hdhdef, Subalgebra.coe_mul]
    exact isHomogeneousOfDegree_mul hg hw
  have hhq : h ∉ q := fun hmem => by
    rw [hhdef] at hmem
    exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).elim hgq hwq
  obtain ⟨c0, hc0def⟩ : ∃ c0 : R, c0 = (h : Laurent R r).coeff dh := ⟨_, rfl⟩
  have hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0 := by
    rw [hc0def]
    exact eq_monomial_of_isHomogeneousOfDegree hh
  have hc0 : c0 = (g : Laurent R r).coeff l0 * (w : Laurent R r).coeff dw := by
    rw [hc0def, hhdef, hdhdef, Subalgebra.coe_mul]
    exact ringKrullDimLocalization_coeff_mul hg hw
  have hc0P : ∀ y ∈ P, c0 * y = 0 := by
    intro y hy
    rw [hc0, mul_right_comm, hgP y hy, zero_mul]
  have hc0nP : c0 ∉ P := by
    intro hmem
    have hsq : c0 * c0 = 0 := hc0P c0 hmem
    apply hhq
    have hhh : h * h = 0 := by
      apply Subtype.ext
      show (h : Laurent R r) * (h : Laurent R r) = 0
      rw [hhmono, AddMonoidAlgebra.single_mul_single, hsq, AddMonoidAlgebra.single_zero]
    exact Ideal.IsPrime.mem_of_pow_mem ‹_› 2 (by rw [pow_two, hhh]; exact q.zero_mem)
  have hCdom := ringKrullDimLocalization_isDomain h dh c0 hhmono P hc0nP hc0P
  have hSft : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h1
  have : Algebra.FiniteType k st.algebra := Algebra.FiniteType.trans (S := R) inferInstance hSft
  have : Monoid.FG (Submonoid.powers h) := (Monoid.fg_iff_submonoid_fg _).2 (Submonoid.powers_fg h)
  have hCft : Algebra.FiniteType k (Localization.Away h) :=
    Algebra.FiniteType.trans (S := st.algebra) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers h) _)
  have hCdim := ringKrullDimLocalization_ringKrullDim_away_le k h dh c0 hhmono P hc0nP hc0P hn

  have hdisj : Disjoint (Submonoid.powers h : Set st.algebra) (q : Set st.algebra) := by
    rw [Set.disjoint_left]
    rintro x ⟨N, rfl⟩ hxq
    exact hhq (Ideal.IsPrime.mem_of_pow_mem ‹_› N hxq)
  obtain ⟨qC, hqCdef⟩ : ∃ qC : Ideal (Localization.Away h),
      qC = q.map (algebraMap st.algebra (Localization.Away h)) := ⟨_, rfl⟩
  have hqC : qC.IsPrime := hqCdef ▸
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ q ‹_› hdisj
  have hcomap : qC.comap (algebraMap st.algebra (Localization.Away h)) = q := by
    rw [hqCdef]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) _ ‹_› hdisj
  have hheight : q.height = qC.height := by
    rw [hqCdef, IsLocalization.height_map_of_disjoint (S := Localization.Away h)
      (Submonoid.powers h) q hdisj]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), hn, hheight]

  have hQft : Algebra.FiniteType k (Localization.Away h ⧸ qC) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k qC) (Ideal.Quotient.mkₐ_surjective k qC)
  obtain ⟨φ, hφ⟩ : ∃ φ : st.algebra →ₐ[k] Localization.Away h ⧸ qC,
      ∀ x, φ x = Ideal.Quotient.mk qC (algebraMap st.algebra (Localization.Away h) x) :=
    ⟨(Ideal.Quotient.mkₐ k qC).comp (IsScalarTower.toAlgHom k st.algebra (Localization.Away h)),
      fun x => rfl⟩
  have hind : AlgebraicIndependent k (fun i => φ (u i)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    rw [← MvPolynomial.comp_aeval_apply (f := u) φ p, hφ, Ideal.Quotient.eq_zero_iff_mem] at hp
    apply ringKrullDimLocalization_eq_zero_of_aeval_mem k q hhom u v hu huq hv p
    rw [← hcomap]
    exact hp
  have hB : (r : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away h ⧸ qC) :=
    le_ringKrullDim_of_algebraicIndependent _ hind
  exact ringKrullDimLocalization_height_le k (Localization.Away h) qC hB hCdim

end AffineStage

section

variable {X : Scheme.{u}}

private theorem pointCorr_degreeSet_of_mem_inter (st : Stage X) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ q' : Ideal (st.affine V).algebra, (st.affine V).IsPoint q' ∧ degreeSet q' = degreeSet q := by
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hxU, hxV⟩
  have hW : X.affineBasicOpen a = X.affineBasicOpen b := Subtype.ext hab
  obtain ⟨q1, hq1, hq1x, hd1, -⟩ := pointCorr_to_basicOpen st U a _ rfl x hxU hxa q hq hqx
  obtain ⟨q2, hq2, -, hd2, -⟩ := pointCorr_of_basicOpen st V b _ hW x hxV hxa q1 hq1 hq1x
  exact ⟨q2, hq2, hd2.symm.trans hd1⟩

private theorem finite_degreeSets_affine {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (h1 : st.S1) :
    {N : Set (Fin r → ℤ) | ∃ q : Ideal st.algebra, st.IsPoint q ∧ degreeSet q = N}.Finite := by
  classical
  obtain ⟨s, hs⟩ := h1
  let P : Finset (Laurent R r × (Fin r → ℤ)) :=
    s.biUnion (fun x => x.coeff.support.image (fun l => (Laurent.component x l, l)))
  have hPhom : ∀ p ∈ P, p.1.IsHomogeneousOfDegree p.2 := by
    intro p hp
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  have hPmem : ∀ p ∈ P, p.1 ∈ st.algebra := by
    intro p hp
    obtain ⟨x, hxs, hx⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact st.algebra_isGraded x (hs ▸ Algebra.subset_adjoin hxs) l
  set G : Set (Laurent R r) := ((P.image Prod.fst : Finset (Laurent R r)) : Set (Laurent R r)) with hG
  have hadj : st.algebra ≤ Algebra.adjoin R G := by
    rw [← hs]
    refine Algebra.adjoin_le fun x hxs => ?_
    have hx : x = ∑ l ∈ x.coeff.support, Laurent.component x l := by
      rw [← AddMonoidAlgebra.coeff_inj]
      ext m
      simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact Finsupp.notMem_support_iff.1 h
    rw [hx]
    refine Subalgebra.sum_mem _ fun l hl => Algebra.subset_adjoin ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(Laurent.component x l, l),
      Finset.mem_biUnion.2 ⟨x, hxs, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩, rfl⟩)
  have hadj' : Algebra.adjoin R G ≤ st.algebra := by
    refine Algebra.adjoin_le fun g hg => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
    exact hPmem p hp
  let D : Ideal st.algebra → Set (Fin r → ℤ) := fun Q =>
    {l | ∃ p ∈ P, p.2 = l ∧ ∃ h : p.1 ∈ st.algebra, (⟨p.1, h⟩ : st.algebra) ∉ Q}
  have key : ∀ (Q : Ideal st.algebra) [Q.IsPrime],
      degreeSet Q = (AddSubmonoid.closure (D Q) : Set (Fin r → ℤ)) := by
    intro Q _
    apply Set.Subset.antisymm
    · rintro l ⟨x, hx, hxQ⟩
      have pred : ∀ y (hy : y ∈ Algebra.adjoin R G), ∀ m (h : Laurent.component y m ∈ st.algebra),
          (⟨_, h⟩ : st.algebra) ∉ Q → m ∈ AddSubmonoid.closure (D Q) := by
        intro y hy
        induction hy using Algebra.adjoin_induction with
        | mem g hg =>
          intro m h hnot
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
          by_cases hm : m = p.2
          · subst hm
            apply AddSubmonoid.subset_closure
            refine ⟨p, hp, rfl, hPmem p hp, ?_⟩
            have he : (⟨_, h⟩ : st.algebra) = ⟨p.1, hPmem p hp⟩ :=
              Subtype.ext (eq_monomial_of_isHomogeneousOfDegree (hPhom p hp)).symm
            rwa [he] at hnot
          · exfalso
            apply hnot
            have he : (⟨_, h⟩ : st.algebra) = 0 := by
              apply Subtype.ext
              show Laurent.monomial m (p.1.coeff m) = 0
              rw [hPhom p hp m hm]
              simp [Laurent.monomial]
            rw [he]
            exact Q.zero_mem
        | algebraMap a =>
          intro m h hnot
          by_cases hm : m = 0
          · subst hm
            exact AddSubmonoid.zero_mem _
          · exfalso
            apply hnot
            have he : (⟨_, h⟩ : st.algebra) = 0 := by
              apply Subtype.ext
              show Laurent.monomial m ((algebraMap R (Laurent R r) a).coeff m) = 0
              rw [AddMonoidAlgebra.coe_algebraMap]
              simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, Ne.symm hm]
            rw [he]
            exact Q.zero_mem
        | add y z hy hz ihy ihz =>
          intro m h hnot
          have hy' := st.algebra_isGraded _ (hadj' hy) m
          have hz' := st.algebra_isGraded _ (hadj' hz) m
          have hsplit : (⟨_, h⟩ : st.algebra) = ⟨_, hy'⟩ + ⟨_, hz'⟩ := by
            apply Subtype.ext
            show Laurent.monomial m ((y + z).coeff m) =
              Laurent.monomial m (y.coeff m) + Laurent.monomial m (z.coeff m)
            simp only [Laurent.monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              AddMonoidAlgebra.single_add]
          rw [hsplit] at hnot
          by_cases hyQ : (⟨_, hy'⟩ : st.algebra) ∈ Q
          · exact ihz m hz' (fun hzQ => hnot (Q.add_mem hyQ hzQ))
          · exact ihy m hy' hyQ
        | mul y z hy hz ihy ihz =>
          intro m h hnot
          have hyA := hadj' hy
          have hzA := hadj' hz
          have hsplit : (⟨_, h⟩ : st.algebra) = ∑ a ∈ y.coeff.support,
              (⟨_, st.algebra_isGraded _ hyA a⟩ : st.algebra) *
                ⟨_, st.algebra_isGraded _ hzA (-a + m)⟩ := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            simp only [Subalgebra.coe_mul]
            show Laurent.monomial m ((y * z).coeff m) = ∑ a ∈ y.coeff.support,
              Laurent.monomial a (y.coeff a) * Laurent.monomial (-a + m) (z.coeff (-a + m))
            simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel_left]
            rw [← AddMonoidAlgebra.coeff_inj]
            ext n
            simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
            split_ifs with hmn
            · rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
            · simp
          rw [hsplit] at hnot
          obtain ⟨a, -, ha⟩ : ∃ a ∈ y.coeff.support,
              (⟨_, st.algebra_isGraded _ hyA a⟩ : st.algebra) *
                ⟨_, st.algebra_isGraded _ hzA (-a + m)⟩ ∉ Q := by
            by_contra hcon
            push Not at hcon
            exact hnot (Q.sum_mem hcon)
          have h1 := ihy a (st.algebra_isGraded _ hyA a) (fun h' => ha (Q.mul_mem_right _ h'))
          have h2 := ihz (-a + m) (st.algebra_isGraded _ hzA (-a + m)) (fun h' => ha (Q.mul_mem_left _ h'))
          have h3 := AddSubmonoid.add_mem _ h1 h2
          rwa [add_neg_cancel_left] at h3
      apply pred x (hadj x.2) l (st.algebra_isGraded _ x.2 l)
      have he : (⟨_, st.algebra_isGraded _ x.2 l⟩ : st.algebra) = x :=
        Subtype.ext (eq_monomial_of_isHomogeneousOfDegree hx).symm
      rw [he]
      exact hxQ
    · show ((AddSubmonoid.closure (D Q) : AddSubmonoid (Fin r → ℤ)) : Set (Fin r → ℤ)) ⊆
        (degreeMonoid Q : Set (Fin r → ℤ))
      refine (AddSubmonoid.closure_le (S := degreeMonoid Q)).2 ?_
      rintro l ⟨p, hp, rfl, hmem, hnot⟩
      exact ⟨⟨p.1, hmem⟩, hPhom p hp, hnot⟩
  refine ((Set.Finite.finite_subsets (P.image Prod.snd).finite_toSet).image
    (fun T => (AddSubmonoid.closure T : Set (Fin r → ℤ)))).subset ?_
  rintro N ⟨q, hq, rfl⟩
  have := hq.1
  refine ⟨D q, ?_, (key q).symm⟩
  rintro l ⟨p, hp, rfl, -⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, rfl⟩)

end

theorem Stage.finite_degreeSets {X : Scheme.{u}} [CompactSpace X] (st : Stage X)
    (h1 : ∀ U : X.affineOpens, (st.affine U).S1) :
    {N : Set (Fin st.r → ℤ) | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra),
      (st.affine U).IsPoint q ∧ degreeSet q = N}.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V.1 : Set X))
    (fun V => V.1.isOpen) (by
      intro x _
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩)
  refine (Set.Finite.biUnion t.finite_toSet
    (fun V _ => finite_degreeSets_affine (st.affine V) (h1 V))).subset ?_
  rintro N ⟨U, q, hq, rfl⟩
  obtain ⟨⟨x, hxU⟩, hqx⟩ := st.exists_mem_of_isPoint U q hq
  obtain ⟨V, hVt, hxV⟩ : ∃ V ∈ t, x ∈ V.1 := by
    have := ht (Set.mem_univ x)
    simpa using this
  obtain ⟨q', hq', hdeg⟩ := pointCorr_degreeSet_of_mem_inter st U V x hxU hxV q hq hqx
  exact Set.mem_biUnion hVt ⟨q', hq', hdeg⟩

end LargeCharacteristic

end
