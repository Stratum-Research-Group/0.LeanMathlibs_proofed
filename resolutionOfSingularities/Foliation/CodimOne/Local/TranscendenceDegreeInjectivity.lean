import Mathlib

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

universe u

namespace Foliation.CodimOne.Local

open Cardinal Polynomial

theorem trdeg_quotient_lt {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {n : ℕ}
    (hn : Algebra.trdeg k R = n) (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) :
    Algebra.trdeg k (R ⧸ p) < n := by
  classical
  by_contra hge
  push Not at hge
  have hle : Algebra.trdeg k (R ⧸ p) ≤ n := hn ▸ trdeg_le_of_surjective (Ideal.Quotient.mkₐ k p)
    Ideal.Quotient.mk_surjective
  have heq : Algebra.trdeg k (R ⧸ p) = n := le_antisymm hle hge
  haveI : FaithfulSMul k (R ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective k (R ⧸ p)).2 (algebraMap k (R ⧸ p)).injective
  obtain ⟨ι, xb, hxb⟩ := exists_isTranscendenceBasis' k (A := R ⧸ p)
  have hcard : #ι = n := by rw [hxb.cardinalMk_eq_trdeg, heq]
  haveI : Finite ι := Cardinal.lt_aleph0_iff_finite.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  let x : ι → R := fun i => (Ideal.Quotient.mk_surjective (xb i)).choose
  have hx : ∀ i, Ideal.Quotient.mk p (x i) = xb i := fun i => (Ideal.Quotient.mk_surjective (xb i)).choose_spec
  have hxi : AlgebraicIndependent k x := by
    apply AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k p)
    have : (Ideal.Quotient.mkₐ k p) ∘ x = xb := _root_.funext fun i => hx i
    rw [this]; exact hxb.1
  have hxT : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hn, hcard])
  have halg := hxT.isAlgebraic
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨Q, hQ0, hQa⟩ := halg.isAlgebraic a
  obtain ⟨Q1, hQ1, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ0 0
  rw [_root_.map_zero, sub_zero] at hQ1 hndvd
  have hc0 : Q1.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.2 h)
  have hQ1a : aeval a Q1 = 0 := by
    rw [hQ1, _root_.map_mul, _root_.map_pow, aeval_X] at hQa
    exact (mul_eq_zero.1 hQa).resolve_left (pow_ne_zero _ ha0)
  have hmem : ((Q1.coeff 0 : Algebra.adjoin k (Set.range x)) : R) ∈ p := by
    obtain ⟨Q2, hQ2⟩ := Polynomial.X_dvd_sub_C (p := Q1)
    have e := congrArg (aeval a) hQ2
    rw [_root_.map_sub, aeval_C, hQ1a, zero_sub, _root_.map_mul, aeval_X] at e
    have : algebraMap (Algebra.adjoin k (Set.range x)) R (Q1.coeff 0) = -(a * aeval a Q2) := by
      rw [← e, neg_neg]
    rw [show ((Q1.coeff 0 : Algebra.adjoin k (Set.range x)) : R) =
      algebraMap (Algebra.adjoin k (Set.range x)) R (Q1.coeff 0) from rfl, this]
    exact p.neg_mem_iff.2 (p.mul_mem_right _ hap)
  have hc : ((Q1.coeff 0 : Algebra.adjoin k (Set.range x)) : R) ∈ (MvPolynomial.aeval (R := k) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact (Q1.coeff 0).2
  obtain ⟨P, hP⟩ := hc
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hc0
    apply Subtype.ext
    rw [← hP]; simp
  apply hP0
  apply (algebraicIndependent_iff_injective_aeval.1 hxb.1)
  rw [_root_.map_zero]
  have : (MvPolynomial.aeval xb) P = Ideal.Quotient.mk p ((MvPolynomial.aeval x) P) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hfun : (fun i => (Ideal.Quotient.mkₐ k p) (x i)) = xb := _root_.funext fun i => hx i
    rw [hfun]
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  have hP' : (MvPolynomial.aeval x) P = ((Q1.coeff 0 : Algebra.adjoin k (Set.range x)) : R) := hP
  rw [hP']
  exact hmem

theorem isAlgebraic_map_of_injective_algHom {k A T : Type*} [Field k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
    (B : Subalgebra k A) (g : A →ₐ[k] T) (hg : Function.Injective g) {x : A} (hx : IsAlgebraic B x) :
    IsAlgebraic (B.map g) (g x) := by
  obtain ⟨Q, hQ0, hQ⟩ := hx
  let e := Subalgebra.equivMapOfInjective B g hg
  refine ⟨Q.map (e : B →+* B.map g), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.injective).2 hQ0
  · rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap (B.map g) T).comp (e : B →+* B.map g) = (g : A →+* T).comp (algebraMap B A) := by
      ext b; rfl
    rw [hcomp]
    calc eval₂ ((g : A →+* T).comp (algebraMap B A)) (g x) Q
        = (g : A →+* T) (eval₂ (algebraMap B A) x Q) := (Polynomial.hom_eval₂ Q _ _ x).symm
      _ = 0 := by rw [← aeval_def, hQ, _root_.map_zero]

theorem injective_of_trdeg_eq {k R T : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing T]
    [IsDomain T] [Algebra k T] {n : ℕ} (hn : Algebra.trdeg k R = n) (f : R →ₐ[k] T) {ι : Type u} [Fintype ι]
    (hι : Fintype.card ι = n) (F : ι → T) (hF : AlgebraicIndependent k F)
    (halg : ∀ i, IsAlgebraic f.range (F i)) :
    Function.Injective f ∧ ∀ r, IsAlgebraic (Algebra.adjoin k (Set.range F)) (f r) := by
  classical
  set S := f.range with hSdef
  let A := Subalgebra.algebraicClosure S T
  letI : CommRing A := A.toCommRing
  let aSA : Algebra S A := A.algebra
  letI : Algebra S A := aSA
  letI : SMul S A := aSA.toSMul
  let aKS : Algebra k S := S.algebra
  let aKA : Algebra k A := (A.restrictScalars k).algebra
  letI : Algebra k A := aKA
  letI : @IsScalarTower k S A aKS.toSMul aSA.toSMul aKA.toSMul :=
    @IsScalarTower.of_algebraMap_eq k S A inferInstance S.toCommSemiring A.toSemiring
      aKS aSA aKA (fun _ => rfl)
  let aAT : Algebra A T := A.toAlgebra
  letI : Algebra A T := aAT
  haveI : FaithfulSMul k S := (faithfulSMul_iff_algebraMap_injective k S).2 (algebraMap k S).injective
  haveI : FaithfulSMul S A := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    exact Subtype.ext (congrArg (fun y : A => (y : T)) h)
  have h1 := trdeg_add_eq (R := k) (S := S) (A := A)
  rw [trdeg_eq_zero (R := S) (A := A), add_zero] at h1
  let F' : ι → A := fun i => ⟨F i, halg i⟩
  let valk : A →ₐ[k] T :=
    { toRingHom := A.val.toRingHom
      commutes' := fun _ => rfl }
  have hF' : AlgebraicIndependent k F' := by
    apply AlgebraicIndependent.of_comp valk
    exact hF
  have hcardle : (n : Cardinal) ≤ Algebra.trdeg k A := by
    rw [← hι, ← Cardinal.mk_fintype]; exact hF'.cardinalMk_le_trdeg
  have hSle : Algebra.trdeg k S ≤ n := hn ▸ trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hSn : Algebra.trdeg k S = n := le_antisymm hSle (h1 ▸ hcardle)
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, ha0⟩ := hne
    have hker : RingHom.ker (f : R →+* T) ≠ ⊥ := by
      intro h; apply ha0
      have : a ∈ RingHom.ker (f : R →+* T) := ha
      rw [h] at this; exact this
    haveI : (RingHom.ker (f : R →+* T)).IsPrime := RingHom.ker_isPrime _
    have hlt := trdeg_quotient_lt hn (RingHom.ker (f : R →+* T)) hker
    have heq : Algebra.trdeg k (R ⧸ RingHom.ker (f : R →+* T)) = Algebra.trdeg k S :=
      (Ideal.quotientKerEquivRange f).trdeg_eq
    rw [heq, hSn] at hlt
    exact lt_irrefl _ hlt
  · intro r
    have hT : IsTranscendenceBasis k F' :=
      hF'.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← h1, hSn, Cardinal.mk_fintype, hι])
    have halgA := hT.isAlgebraic
    have hr : f r ∈ A := isAlgebraic_algebraMap (⟨f r, ⟨r, rfl⟩⟩ : S)
    have h2 := isAlgebraic_map_of_injective_algHom (Algebra.adjoin k (Set.range F')) valk Subtype.val_injective
      (halgA.isAlgebraic ⟨f r, hr⟩)
    have h3 : (Algebra.adjoin k (Set.range F')).map valk = Algebra.adjoin k (Set.range F) := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    rw [h3] at h2
    exact h2

end Foliation.CodimOne.Local
