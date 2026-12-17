import Foliation.AllRanks.Local.Slicing.EnlargeCoefficientFieldBasics

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section Sloc

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {W : Type} (x : W → E)

def localPolyAtOrigin : Subalgebra k E where
  carrier := {z | ∃ p q : MvPolynomial W K, MvPolynomial.constantCoeff q ≠ 0 ∧ MvPolynomial.aeval x q ≠ 0 ∧
    z = MvPolynomial.aeval x p / MvPolynomial.aeval x q}
  mul_mem' := by
    rintro _ _ ⟨p1, q1, c1, n1, rfl⟩ ⟨p2, q2, c2, n2, rfl⟩
    exact ⟨p1 * p2, q1 * q2, by simp [c1, c2], by simp [n1, n2], by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p1, q1, c1, n1, rfl⟩ ⟨p2, q2, c2, n2, rfl⟩
    refine ⟨p1 * q2 + p2 * q1, q1 * q2, by simp [c1, c2], by simp [n1, n2], ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ n1 n2]
    ring
  algebraMap_mem' c := ⟨MvPolynomial.C (algebraMap k K c), 1, by simp, by simp, by simp⟩

variable {K x}

theorem aeval_mem_localPolyAtOrigin (p : MvPolynomial W K) : MvPolynomial.aeval x p ∈ localPolyAtOrigin K x :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem mem_localPolyAtOrigin_of_mem {c : E} (hc : c ∈ K) : c ∈ localPolyAtOrigin K x := by
  have := aeval_mem_localPolyAtOrigin (x := x) (MvPolynomial.C (⟨c, hc⟩ : K))
  simpa using this

theorem var_mem_localPolyAtOrigin (v : W) : x v ∈ localPolyAtOrigin K x := by
  have := aeval_mem_localPolyAtOrigin (K := K) (x := x) (MvPolynomial.X v)
  simpa using this

variable (K x)

noncomputable def toLocalPolyAtOrigin : MvPolynomial W K →+* localPolyAtOrigin K x :=
  (MvPolynomial.aeval x : MvPolynomial W K →ₐ[K] E).toRingHom.codRestrict (localPolyAtOrigin K x) aeval_mem_localPolyAtOrigin

theorem toLocalPolyAtOrigin_apply (p : MvPolynomial W K) : (toLocalPolyAtOrigin K x p : E) = MvPolynomial.aeval x p := rfl

noncomputable def originIdeal : Ideal (MvPolynomial W K) := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial W K →+* K)

instance originIdeal_isPrime : (originIdeal (W := W) K).IsPrime := RingHom.ker_isPrime _

theorem originIdeal_eq_span_X : originIdeal (W := W) K = Ideal.span (Set.range MvPolynomial.X) := by
  ext p
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image, originIdeal, RingHom.mem_ker,
    MvPolynomial.constantCoeff_eq]
  constructor
  · intro h m hm
    by_contra hall
    push Not at hall
    have hm0 : m = 0 := Finsupp.ext fun i => hall i (Set.mem_univ i)
    rw [hm0, MvPolynomial.mem_support_iff] at hm
    exact hm h
  · intro h
    by_contra h0
    obtain ⟨i, -, hi⟩ := h 0 (MvPolynomial.mem_support_iff.2 h0)
    exact hi rfl

noncomputable abbrev localPolyAtOriginAlgebra : Algebra (MvPolynomial W K) (localPolyAtOrigin K x) := (toLocalPolyAtOrigin K x).toAlgebra

variable {K x}

theorem isLocalization_localPolyAtOrigin (hind : AlgebraicIndependent K x) :
    @IsLocalization _ _ (originIdeal (W := W) K).primeCompl (localPolyAtOrigin K x) _ (localPolyAtOriginAlgebra K x) := by
  letI := localPolyAtOriginAlgebra K x
  have hinj := algebraicIndependent_iff_injective_aeval.1 hind
  have hne : ∀ q : MvPolynomial W K, MvPolynomial.constantCoeff q ≠ 0 → MvPolynomial.aeval x q ≠ 0 := by
    intro q hq h0
    apply hq
    have : q = 0 := hinj (by rw [h0, map_zero])
    rw [this, map_zero]
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    have hq0 : MvPolynomial.constantCoeff q ≠ 0 := fun h => hq ((RingHom.mem_ker).2 h)
    refine IsUnit.of_mul_eq_one (⟨(MvPolynomial.aeval x q)⁻¹, ⟨1, q, hq0, hne q hq0, by simp⟩⟩ : localPolyAtOrigin K x)
      (Subtype.ext ?_)
    show MvPolynomial.aeval x q * (MvPolynomial.aeval x q)⁻¹ = 1
    exact mul_inv_cancel₀ (hne q hq0)
  · rintro ⟨z, p, q, hq0, hq1, rfl⟩
    refine ⟨⟨p, ⟨q, fun h => hq0 ((RingHom.mem_ker).1 h)⟩⟩, Subtype.ext ?_⟩
    show MvPolynomial.aeval x p / MvPolynomial.aeval x q * MvPolynomial.aeval x q = MvPolynomial.aeval x p
    field_simp
  · intro a b hab
    refine ⟨1, ?_⟩
    have : MvPolynomial.aeval x a = MvPolynomial.aeval x b := congrArg Subtype.val hab
    rw [hinj this]

theorem isIntegrallyClosed_localPolyAtOrigin (hind : AlgebraicIndependent K x) : IsIntegrallyClosed (localPolyAtOrigin K x) := by
  letI := localPolyAtOriginAlgebra K x
  haveI := isLocalization_localPolyAtOrigin hind
  haveI : IsIntegrallyClosed (MvPolynomial W K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact isIntegrallyClosed_of_isLocalization (R := MvPolynomial W K) (localPolyAtOrigin K x) (originIdeal (W := W) K).primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

theorem isLocalRing_localPolyAtOrigin (hind : AlgebraicIndependent K x) : IsLocalRing (localPolyAtOrigin K x) := by
  letI := localPolyAtOriginAlgebra K x
  haveI : IsLocalization.AtPrime (localPolyAtOrigin K x) (originIdeal (W := W) K) := isLocalization_localPolyAtOrigin hind
  exact IsLocalization.AtPrime.isLocalRing (localPolyAtOrigin K x) (originIdeal (W := W) K)

def localPolyAtOriginVar (v : W) : localPolyAtOrigin K x := ⟨x v, var_mem_localPolyAtOrigin v⟩

theorem maximalIdeal_localPolyAtOrigin (hind : AlgebraicIndependent K x) [IsLocalRing (localPolyAtOrigin K x)] :
    maximalIdeal (localPolyAtOrigin K x) = Ideal.span (Set.range (localPolyAtOriginVar (K := K) (x := x))) := by
  letI := localPolyAtOriginAlgebra K x
  haveI : IsLocalization.AtPrime (localPolyAtOrigin K x) (originIdeal (W := W) K) := isLocalization_localPolyAtOrigin hind
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (originIdeal (W := W) K) (localPolyAtOrigin K x), originIdeal_eq_span_X, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, Subtype.ext (by simp [localPolyAtOriginVar, RingHom.algebraMap_toAlgebra, toLocalPolyAtOrigin_apply])⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, Subtype.ext (by simp [localPolyAtOriginVar, RingHom.algebraMap_toAlgebra, toLocalPolyAtOrigin_apply])⟩

theorem localPolyAtOrigin_ringHom_ext (hind : AlgebraicIndependent K x) {B : Type*} [CommRing B] (φ₁ φ₂ : localPolyAtOrigin K x →+* B)
    (hK : ∀ (c : E) (hc : c ∈ K), φ₁ ⟨c, mem_localPolyAtOrigin_of_mem hc⟩ = φ₂ ⟨c, mem_localPolyAtOrigin_of_mem hc⟩)
    (hx : ∀ v, φ₁ (localPolyAtOriginVar v) = φ₂ (localPolyAtOriginVar v)) : φ₁ = φ₂ := by
  letI := localPolyAtOriginAlgebra K x
  haveI := isLocalization_localPolyAtOrigin hind
  apply IsLocalization.ringHom_ext (originIdeal (W := W) K).primeCompl
  apply MvPolynomial.ringHom_ext
  · intro a
    have e : algebraMap (MvPolynomial W K) (localPolyAtOrigin K x) (MvPolynomial.C a) = ⟨(a : E), mem_localPolyAtOrigin_of_mem a.2⟩ :=
      Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, toLocalPolyAtOrigin_apply])
    simp only [RingHom.comp_apply, e]
    exact hK a a.2
  · intro v
    have e : algebraMap (MvPolynomial W K) (localPolyAtOrigin K x) (MvPolynomial.X v) = localPolyAtOriginVar v :=
      Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, toLocalPolyAtOrigin_apply, localPolyAtOriginVar])
    simp only [RingHom.comp_apply, e]
    exact hx v

end Sloc

end Foliation.AllRanks.Local.Slicing
