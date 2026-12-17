import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousCoordinateEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.FrobeniusFinite
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FrobeniusFinitePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization

open Polynomial IsLocalRing

theorem exists_ne_zero_mul_mem_of_isIntegral {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] {n : ℕ}
    (g : Fin n → B) (hfin : Module.Finite (aevalConsOneMulX (A := A) g).range
      (integralClosure (aevalConsOneMulX (A := A) g).range (FractionRing (aevalConsOneMulX (A := A) g).range)))
    (hex : ∀ b : B, ∃ e : ℕ, C b * X ^ e ∈ (aevalConsOneMulX (A := A) g).range) :
    ∃ c : B, c ≠ 0 ∧ ∀ y : FractionRing B, IsIntegral B y →
      ∃ s : B, algebraMap B (FractionRing B) c * y = algebraMap B (FractionRing B) s := by
  classical
  set S := (aevalConsOneMulX (A := A) g).range with hSdef
  obtain ⟨d, hd0, hd⟩ := CohenStructureAndGRings.HomogeneousExpansion.exists_ne_zero_mem_conductor_of_finite_integralClosure hfin
  choose eB heB using hex
  have hXm : (X : B[X]) ∈ S := X_mem_range_aevalConsOneMulX g
  have hdB : (d : B[X]) ≠ 0 := fun h => hd0 (Subtype.ext h)
  refine ⟨(d : B[X]).leadingCoeff, leadingCoeff_ne_zero.mpr hdB, fun y hy => ?_⟩
  let K := FractionRing B
  let Fp := FractionRing B[X]
  let ι : B[X] →+* Fp := algebraMap B[X] Fp
  have hι : Function.Injective ι := IsFractionRing.injective B[X] Fp
  have hιC : Function.Injective (ι.comp (C : B →+* B[X])) := hι.comp (C_injective)
  let fK : K →+* Fp := IsFractionRing.lift hιC
  have hfK : ∀ x : B, fK (algebraMap B K x) = ι (C x) := fun x => IsFractionRing.lift_algebraMap hιC x
  have hAlgebraMapEqIota : ∀ x : S, algebraMap S Fp x = ι x := fun x => rfl
  have hSinj : Function.Injective (algebraMap S Fp) := fun x x' h => Subtype.ext (hι h)
  let jl : FractionRing S →+* Fp := IsFractionRing.lift hSinj
  have hjl : ∀ x : S, jl (algebraMap S (FractionRing S) x) = ι x := fun x => IsFractionRing.lift_algebraMap hSinj x
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors B) y
  simp only at hab
  have hb0 : (b : B) ≠ 0 := nonZeroDivisors.ne_zero b.2
  set z := fK y with hzdef
  have hzb : z * ι (C (b : B)) = ι (C a) := by
    have := congrArg fK hab
    rwa [map_mul, hfK, hfK] at this
  obtain ⟨P, hPm, hP⟩ := hy
  have hcomp : fK.comp (algebraMap B K) = ι.comp C := RingHom.ext hfK
  have hz : eval₂ (ι.comp C) z P = 0 := by
    rw [← hcomp, ← hom_eval₂, hP, map_zero]
  set Q := P.map (C : B →+* B[X]) with hQdef
  have hQ : eval₂ ι z Q = 0 := by rw [hQdef, eval₂_map]; exact hz
  have hQnd : Q.natDegree = P.natDegree := natDegree_map_eq_of_injective C_injective P
  set e := ∑ i ∈ Finset.range (P.natDegree + 1), eB (P.coeff i) with hedef
  set Qs := Q.scaleRoots (X ^ e) with hQsdef
  have hQsm : Qs.Monic := (monic_scaleRoots_iff _).mpr (hPm.map C)
  have hQs0 : eval₂ ι (ι (X ^ e) * z) Qs = 0 := scaleRoots_eval₂_eq_zero ι hQ
  have hcoef : ∀ i, Qs.coeff i ∈ S := by
    intro i
    rw [hQsdef, coeff_scaleRoots, hQnd, hQdef, coeff_map]
    rcases lt_trichotomy i P.natDegree with hi | hi | hi
    · rw [← pow_mul]
      refine C_mul_X_pow_mem_range_of_le g (heB (P.coeff i)) ?_
      have h1 : eB (P.coeff i) ≤ e :=
        Finset.single_le_sum (f := fun i => eB (P.coeff i)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have h2 : 1 ≤ P.natDegree - i := by omega
      calc eB (P.coeff i) ≤ e := h1
        _ = e * 1 := (mul_one e).symm
        _ ≤ e * (P.natDegree - i) := Nat.mul_le_mul_left e h2
    · subst hi
      rw [hPm.coeff_natDegree, Nat.sub_self, pow_zero, map_one, one_mul]
      exact one_mem S
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem S
  have hl : Qs ∈ Polynomial.lifts (algebraMap S B[X]) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := lifts_and_natDegree_eq_and_monic hl hQsm
  set w := ι (X ^ e) * z with hwdef
  have hwr : eval₂ (algebraMap S Fp) w r = 0 := by
    have : algebraMap S Fp = ι.comp (algebraMap S B[X]) := RingHom.ext fun x => rfl
    rw [this, ← eval₂_map, hr]
    exact hQs0
  have hN : C a * X ^ eB a * X ^ (e + eB b) ∈ S := mul_mem (heB a) (pow_mem hXm _)
  have hD : C (b : B) * X ^ eB b * X ^ eB a ∈ S := mul_mem (heB b) (pow_mem hXm _)
  have hD0 : (⟨_, hD⟩ : S) ≠ 0 := by
    intro h
    have h' : C (b : B) * X ^ eB b * X ^ eB a = 0 := congrArg Subtype.val h
    simp only [mul_eq_zero, C_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_false] at h'
    exact hb0 h'
  set w0 : FractionRing S := IsLocalization.mk' (FractionRing S) (⟨_, hN⟩ : S)
    (⟨⟨_, hD⟩, mem_nonZeroDivisors_of_ne_zero hD0⟩ : nonZeroDivisors S) with hw0def
  have hιD : ι (C (b : B) * X ^ eB b * X ^ eB a) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hι]
    exact fun h => hD0 (Subtype.ext h)
  have hjw : jl w0 = w := by
    rw [hw0def, IsFractionRing.lift_mk']
    rw [div_eq_iff (by simpa [hAlgebraMapEqIota] using hιD)]
    simp only [hAlgebraMapEqIota]
    calc ι (C a * X ^ eB a * X ^ (e + eB b)) = ι (X ^ e) * (z * ι (C (b : B))) * ι (X ^ eB b * X ^ eB a) := by
          rw [hzb]; simp only [map_mul, map_pow]; ring
      _ = w * ι (C (b : B) * X ^ eB b * X ^ eB a) := by rw [hwdef]; simp only [map_mul]; ring
  have hw0int : IsIntegral S w0 := by
    refine ⟨r, hrm, ?_⟩
    apply jl.injective
    rw [hom_eval₂, map_zero, hjw]
    have : jl.comp (algebraMap S (FractionRing S)) = algebraMap S Fp := RingHom.ext hjl
    rw [this]
    exact hwr
  obtain ⟨s, hs⟩ := hd w0 hw0int
  have hs' : ι (d : B[X]) * w = ι (s : B[X]) := by
    have := congrArg jl hs
    rwa [map_mul, hjl, hjl, hjw] at this
  have heq : (d : B[X]) * X ^ e * C a = (s : B[X]) * C (b : B) := by
    apply hι
    rw [map_mul, map_mul, map_mul, ← hzb, ← hs', hwdef]
    ring
  have hc := congrArg (fun q : B[X] => q.coeff ((d : B[X]).natDegree + e)) heq
  simp only [coeff_mul_C, coeff_mul_X_pow] at hc
  refine ⟨(s : B[X]).coeff ((d : B[X]).natDegree + e), ?_⟩
  have hbK : algebraMap B K (b : B) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  apply mul_right_cancel₀ hbK
  rw [mul_assoc, hab, ← map_mul, ← map_mul, leadingCoeff, hc]

theorem finite_integralClosure_of_range_aevalConsOneMulX {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [IsNoetherianRing B] {n : ℕ}
    (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (hfin : Module.Finite (aevalConsOneMulX (A := A) (fun i => f (MvPolynomial.X i))).range
      (integralClosure (aevalConsOneMulX (A := A) (fun i => f (MvPolynomial.X i))).range
        (FractionRing (aevalConsOneMulX (A := A) (fun i => f (MvPolynomial.X i))).range))) :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  have hex : ∀ b : B, ∃ e : ℕ, C b * X ^ e ∈ (aevalConsOneMulX (A := A) (fun i => f (MvPolynomial.X i))).range := by
    intro b
    obtain ⟨q, rfl⟩ := hf b
    exact exists_C_mul_X_pow_mem_range _ f (fun i => rfl) q
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_mul_mem_of_isIntegral _ hfin hex
  let K := FractionRing B
  have hcK : algebraMap B K c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective B K)]; exact hc0
  let M0 := LinearMap.range (Algebra.linearMap B K)
  let L : integralClosure B K →ₗ[B] K := c • (integralClosure B K).toSubmodule.subtype
  have hL : ∀ y, L y ∈ M0 := by
    intro y
    obtain ⟨s, hs⟩ := hc y y.2
    exact ⟨s, by
      simp only [L, LinearMap.smul_apply, Algebra.linearMap_apply, Algebra.smul_def]
      exact hs.symm⟩
  let L' := L.codRestrict M0 hL
  have hinj : Function.Injective L' := by
    intro y y' h
    have h' : L y = L y' := congrArg Subtype.val h
    simp only [L, LinearMap.smul_apply, Algebra.smul_def] at h'
    exact Subtype.ext (mul_left_cancel₀ hcK h')
  have : Module.Finite B M0 := Module.Finite.range _
  exact Module.Finite.of_injective L' hinj

theorem finiteNormalization_of_isAdicComplete (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hA : IsAdicComplete (maximalIdeal A) A) [CharP (ResidueField A) p] (hF : IsFrobeniusFinite p (ResidueField A)) :
    FiniteNormalization A := by
  intro B _ _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType A B›
  refine finite_integralClosure_of_range_aevalConsOneMulX f hf ?_
  set g : Fin n → B := fun i => f (MvPolynomial.X i)
  refine CohenStructureAndGRings.gradedQuotientFiniteIntegralClosure p A hA hF (n + 1) (aevalConsOneMulX (A := A) g).range (aevalConsOneMulX (A := A) g).rangeRestrict
    (AlgHom.rangeRestrict_surjective _) ?_
  rw [ker_rangeRestrict_aevalConsOneMulX]
  exact ker_aevalConsOneMulX_isHomogeneous g

theorem finiteNormalization_of_frobeniusLiftBase (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
      (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → FiniteNormalization Λ := by
  intro Λ _ _ red e m s t φ hB
  have : IsNoetherianRing Λ := hB.noeth
  let eq : ResidueField Λ ≃+* κ :=
    (Ideal.quotEquivOfEq hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hB.red_surj)
  haveI : CharP (ResidueField Λ) p :=
    charP_of_injective_ringHom (f := (eq.symm : κ →+* ResidueField Λ)) eq.symm.injective p
  have hκ : IsFrobeniusFinite p κ := FrobeniusLiftBase.FrobeniusFiniteIntegralClosure.isFrobeniusFinite_of_isPBasis p hB.pbasis
  have hF : IsFrobeniusFinite p (ResidueField Λ) := CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType.frobenius_finite_of_ringEquiv p eq.symm hκ
  exact finiteNormalization_of_isAdicComplete p Λ hB.complete hF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization
