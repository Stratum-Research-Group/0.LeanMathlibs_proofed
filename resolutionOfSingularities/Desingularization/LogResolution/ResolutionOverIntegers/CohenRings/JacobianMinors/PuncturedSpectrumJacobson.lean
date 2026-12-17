import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.KrullDimension.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing

universe u

namespace PuncturedSpectrumJacobson

variable {Λ : Type u} [CommRing Λ]

def IsClosedPointOfPuncturedSpectrum [IsLocalRing Λ] (q : Ideal Λ) : Prop :=
  q.IsPrime ∧ q ≠ maximalIdeal Λ ∧ ∀ Q' : Ideal Λ, Q'.IsPrime → q ≤ Q' → Q' = q ∨ Q' = maximalIdeal Λ

theorem isClosedPointOfPuncturedSpectrum_of_maximal_avoiding [IsLocalRing Λ] [IsNoetherianRing Λ] (hJ : PuncturedSpectrumJacobson.{u}) {x : Λ} (hx : x ∈ maximalIdeal Λ)
    (q : Ideal Λ) (hq : q.IsPrime) (hxq : x ∉ q)
    (hmax : ∀ q' : Ideal Λ, q'.IsPrime → q ≤ q' → x ∉ q' → q' = q) : IsClosedPointOfPuncturedSpectrum q := by
  have hne : q ≠ maximalIdeal Λ := fun h => hxq (h ▸ hx)
  have h := hJ Λ q hq hne
  by_contra hcp
  apply hxq
  rw [h, Ideal.mem_sInf]
  rintro Q ⟨hQ, hqQ, hQm, hQcl⟩
  by_contra hxQ
  have := hmax Q hQ hqQ hxQ
  subst this
  exact hcp ⟨hQ, hQm, hQcl⟩

variable (x : Λ)

theorem map_isMaximal_of_isClosedPointOfPuncturedSpectrum [IsLocalRing Λ] (R0 : Type u) [CommRing R0] [Algebra Λ R0]
    [IsLocalization.Away x R0] (hx : x ∈ maximalIdeal Λ) (Q : Ideal Λ) (hQ : IsClosedPointOfPuncturedSpectrum Q) (hxQ : x ∉ Q) :
    (Q.map (algebraMap Λ R0)).IsMaximal := by
  have := hQ.1
  have hd : Disjoint (Submonoid.powers x : Set Λ) Q := (Ideal.disjoint_powers_iff_notMem_of_isPrime x).2 hxQ
  have hpr : (Q.map (algebraMap Λ R0)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) R0 Q hQ.1 hd
  refine ⟨⟨hpr.ne_top, fun J hJ => ?_⟩⟩
  by_contra hJt
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJt
  have hMc : (M.comap (algebraMap Λ R0)).IsPrime := hM.isPrime.comap _
  have hQM : Q ≤ M.comap (algebraMap Λ R0) := fun y hy => hJM (hJ.le (Ideal.mem_map_of_mem _ hy))
  rcases hQ.2.2 _ hMc hQM with h | h
  · have hmc : Q.map (algebraMap Λ R0) = M := by
      rw [← h]; exact IsLocalization.map_under (Submonoid.powers x) R0 M
    exact hJ.not_ge (hmc ▸ hJM)
  · have hxM : algebraMap Λ R0 x ∈ M := by
      show x ∈ M.comap (algebraMap Λ R0)
      rw [h]; exact hx
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hxM (IsLocalization.Away.algebraMap_isUnit x))

theorem isJacobsonRing_away [IsLocalRing Λ] [IsNoetherianRing Λ] (hJ : PuncturedSpectrumJacobson.{u}) (R0 : Type u) [CommRing R0]
    [Algebra Λ R0] [IsLocalization.Away x R0] (hx : x ∈ maximalIdeal Λ) : IsJacobsonRing R0 := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  refine le_antisymm ?_ Ideal.le_jacobson
  intro y hy
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) y
  rw [IsLocalization.mk'_mem_iff]
  let P0 := P.comap (algebraMap Λ R0)
  have hP0 : P0.IsPrime := hP.comap _
  have hxP0 : x ∉ P0 := fun h =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit x))
  have hne : P0 ≠ maximalIdeal Λ := fun h => hxP0 (h ▸ hx)
  have key : a * x ∈ P0 := by
    rw [hJ Λ P0 hP0 hne, Ideal.mem_sInf]
    rintro Q ⟨hQ, hPQ, hQm, hQcl⟩
    by_cases hxQ : x ∈ Q
    · exact Q.mul_mem_left _ hxQ
    refine Q.mul_mem_right _ ?_
    have hmax := map_isMaximal_of_isClosedPointOfPuncturedSpectrum x R0 hx Q ⟨hQ, hQm, hQcl⟩ hxQ
    have hPle : P ≤ Q.map (algebraMap Λ R0) := by
      rw [← IsLocalization.map_under (Submonoid.powers x) R0 P]
      exact Ideal.map_mono hPQ
    have hyQ : IsLocalization.mk' R0 a (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) ∈ Q.map (algebraMap Λ R0) := by
      rw [Ideal.jacobson, Ideal.mem_sInf] at hy
      exact hy ⟨hPle, hmax⟩
    rw [IsLocalization.mk'_mem_iff] at hyQ
    have hd : Disjoint (Submonoid.powers x : Set Λ) Q := (Ideal.disjoint_powers_iff_notMem_of_isPrime x).2 hxQ
    have := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) R0 hQ hd
    rw [← this]; exact hyQ
  exact (hP0.mem_or_mem key).resolve_right hxP0

def IsMaximalAvoiding {A : Type u} [CommRing A] (y : A) (Q : Ideal A) : Prop :=
  Q.IsPrime ∧ y ∉ Q ∧ ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → y ∉ Q' → Q' = Q

section
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (y : A) [IsLocalization.Away y S]

theorem isMaximalAvoiding_comap (M : Ideal S) [hM : M.IsMaximal] : IsMaximalAvoiding y (M.comap (algebraMap A S)) := by
  refine ⟨hM.isPrime.comap _, fun h => hM.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    (IsLocalization.Away.algebraMap_isUnit y)), fun Q' hQ' hle hyQ' => ?_⟩
  have hd : Disjoint (Submonoid.powers y : Set A) Q' := (Ideal.disjoint_powers_iff_notMem_of_isPrime y).2 hyQ'
  have hpr : (Q'.map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers y) S Q' hQ' hd
  have hMle : M ≤ Q'.map (algebraMap A S) := by
    rw [← IsLocalization.map_under (Submonoid.powers y) S M]; exact Ideal.map_mono hle
  have hMeq := hM.eq_of_le hpr.ne_top hMle
  rw [hMeq]; exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers y) S hQ' hd).symm

theorem map_isMaximal_of_isMaximalAvoiding (Q : Ideal A) (hQ : IsMaximalAvoiding y Q) : (Q.map (algebraMap A S)).IsMaximal := by
  have := hQ.1
  have hd : Disjoint (Submonoid.powers y : Set A) Q := (Ideal.disjoint_powers_iff_notMem_of_isPrime y).2 hQ.2.1
  have hpr : (Q.map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers y) S Q hQ.1 hd
  refine ⟨⟨hpr.ne_top, fun J hJ => ?_⟩⟩
  by_contra hJt
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJt
  have hc := isMaximalAvoiding_comap (S := S) y M
  have hQM : Q ≤ M.comap (algebraMap A S) := fun z hz => hJM (hJ.le (Ideal.mem_map_of_mem _ hz))
  have h := hQ.2.2 _ hc.1 hQM hc.2.1
  have hmc : Q.map (algebraMap A S) = M := by
    rw [← h]; exact IsLocalization.map_under (Submonoid.powers y) S M
  exact hJ.not_ge (hmc ▸ hJM)

theorem eq_sInf_isMaximalAvoiding_of_isJacobsonRing [hS : IsJacobsonRing S] (P : Ideal A) (hP : P.IsPrime) (hyP : y ∉ P) :
    P = sInf {Q | P ≤ Q ∧ IsMaximalAvoiding y Q} := by
  refine le_antisymm (le_sInf fun Q hQ => hQ.1) ?_
  intro z hz
  by_contra hzP
  have hd : Disjoint (Submonoid.powers y : Set A) P := (Ideal.disjoint_powers_iff_notMem_of_isPrime y).2 hyP
  have hpr : (P.map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers y) S P hP hd
  have hcm := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers y) S hP hd
  have hzn : algebraMap A S z ∉ P.map (algebraMap A S) := fun h => hzP (by
    rw [← hcm]; exact h)
  rw [← isJacobsonRing_iff_prime_eq.1 hS _ hpr, Ideal.jacobson, Ideal.mem_sInf] at hzn
  push Not at hzn
  obtain ⟨M, ⟨hPM, hM⟩, hzM⟩ := hzn
  have hc := isMaximalAvoiding_comap (S := S) y M
  have hPc : P ≤ M.comap (algebraMap A S) := by
    rw [← hcm]; exact Ideal.comap_mono hPM
  exact hzM ((Ideal.mem_sInf.1 hz) ⟨hPc, hc⟩)

end

theorem ringKrullDim_quotient_le_one [IsLocalRing Λ] (q : Ideal Λ) (hq : IsClosedPointOfPuncturedSpectrum q) : ringKrullDim (Λ ⧸ q) ≤ 1 := by
  have := hq.1
  have h1 : Ring.KrullDimLE 1 (Λ ⧸ q) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI0 hI
    have hcp : (I.comap (Ideal.Quotient.mk q)).IsPrime := hI.comap _
    have hqle : q ≤ I.comap (Ideal.Quotient.mk q) := fun z hz => by
      show Ideal.Quotient.mk q z ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz]; exact I.zero_mem
    have hmc := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I
    rcases hq.2.2 _ hcp hqle with h | h
    · exact absurd (by rw [← hmc, h, Ideal.map_quotient_self]) hI0
    · refine ⟨⟨hI.ne_top, fun J hJ => ?_⟩⟩
      by_contra hJt
      have hJc : J.comap (Ideal.Quotient.mk q) ≠ ⊤ := fun h' => hJt (by
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J, h', Ideal.map_top])
      have hle : maximalIdeal Λ ≤ J.comap (Ideal.Quotient.mk q) := h ▸ Ideal.comap_mono hJ.le
      have heq := (maximalIdeal.isMaximal Λ).eq_of_le hJc hle
      have : J = I := by
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J, ← heq, ← h, hmc]
      exact hJ.ne' this
  exact Ring.krullDimLE_iff.1 h1

end PuncturedSpectrumJacobson

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (p : ℕ) [hp : Fact p.Prime]

theorem invertPJacobsonAndDimLeOne_of_puncturedSpectrumJacobson (hJ : PuncturedSpectrumJacobson.{u}) : InvertPJacobsonAndDimLeOne.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB N
  have := hB.noeth
  have hpm : (p : Λ) ∈ maximalIdeal Λ := by
    rw [hB.maxl]; exact Ideal.subset_span (Set.mem_insert _ _)
  let R0 := Localization.Away (p : Λ)
  have hR0 : IsJacobsonRing R0 := PuncturedSpectrumJacobson.isJacobsonRing_away (p : Λ) hJ R0 hpm
  let S := MvPolynomial (Fin N) R0
  have hloc : IsLocalization.Away (p : MvPolynomial (Fin N) Λ) S := by
    have h1 : IsLocalization ((Submonoid.powers (p : Λ)).map (C : Λ →+* MvPolynomial (Fin N) Λ)) S :=
      inferInstance
    rw [Submonoid.map_powers, map_natCast] at h1
    exact h1
  refine ⟨fun P hP hpP => PuncturedSpectrumJacobson.eq_sInf_isMaximalAvoiding_of_isJacobsonRing (S := S) _ P hP hpP, fun Q hQ => ?_⟩
  have hQ' : PuncturedSpectrumJacobson.IsMaximalAvoiding (p : MvPolynomial (Fin N) Λ) Q := hQ
  have hM' := PuncturedSpectrumJacobson.map_isMaximal_of_isMaximalAvoiding (S := S) _ Q hQ'
  set M' := Q.map (algebraMap (MvPolynomial (Fin N) Λ) S) with hM'def
  have hq0 : (M'.comap (C : R0 →+* S)).IsMaximal := by
    rw [← Ideal.mk_ker (I := M'), RingHom.ker_eq_comap_bot, Ideal.comap_comap]
    have := (Ideal.bot_quotient_isMaximal_iff _).mpr hM'
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _
      (MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing M') ⊥
  have := hQ'.1
  have hd : Disjoint (Submonoid.powers (p : MvPolynomial (Fin N) Λ) : Set (MvPolynomial (Fin N) Λ)) Q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hQ'.2.1
  have hQc : M'.comap (algebraMap (MvPolynomial (Fin N) Λ) S) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (p : MvPolynomial (Fin N) Λ)) S hQ'.1 hd
  have hcomp : (algebraMap (MvPolynomial (Fin N) Λ) S).comp (C : Λ →+* MvPolynomial (Fin N) Λ) =
      (C : R0 →+* S).comp (algebraMap Λ R0) := by
    refine RingHom.ext fun a => ?_
    show MvPolynomial.map (algebraMap Λ R0) (C a) = C (algebraMap Λ R0 a)
    exact MvPolynomial.map_C _ _
  have hqeq : Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ) = (M'.comap (C : R0 →+* S)).comap (algebraMap Λ R0) := by
    rw [← hQc, Ideal.comap_comap, Ideal.comap_comap, hcomp]
  have hmax : PuncturedSpectrumJacobson.IsMaximalAvoiding (p : Λ) (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)) := by
    rw [hqeq]; exact PuncturedSpectrumJacobson.isMaximalAvoiding_comap (S := R0) (p : Λ) _
  exact PuncturedSpectrumJacobson.ringKrullDim_quotient_le_one _ (PuncturedSpectrumJacobson.isClosedPointOfPuncturedSpectrum_of_maximal_avoiding hJ hpm _ hmax.1 hmax.2.1 hmax.2.2)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
