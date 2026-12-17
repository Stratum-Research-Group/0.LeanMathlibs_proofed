import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.HomogeneousComponentPoly
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
import Mathlib.RingTheory.Polynomial.IsIntegral
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {A : Type u} [CommRing A] {N : ℕ} {S : Type u} [CommRing S] [Algebra A S]
  (φ : MvPolynomial (Fin N) A →ₐ[A] S)

noncomputable def mvPolynomialHomogeneousExpansion : MvPolynomial (Fin N) A →+* Polynomial S :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap A S))
    fun i => Polynomial.X * Polynomial.C (φ (MvPolynomial.X i))

theorem mvPolynomialHomogeneousExpansion_of_isHomogeneous {q : MvPolynomial (Fin N) A} {n : ℕ} (hq : q.IsHomogeneous n) :
    mvPolynomialHomogeneousExpansion φ q = Polynomial.C (φ q) * Polynomial.X ^ n := by
  rw [mvPolynomialHomogeneousExpansion, MvPolynomial.coe_eval₂Hom,
    Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.eval₂_mul_of_isHomogeneous _ (fun i => Polynomial.C (φ (MvPolynomial.X i))) _ hq,
    mul_comm]
  congr 1
  have h1 : φ q = MvPolynomial.eval₂ (algebraMap A S) (fun i => φ (MvPolynomial.X i)) q := by
    conv_lhs => rw [MvPolynomial.aeval_unique φ]
    rfl
  rw [h1, MvPolynomial.eval₂_comp_left]
  rfl

theorem coeff_mvPolynomialHomogeneousExpansion (q : MvPolynomial (Fin N) A) (k : ℕ) :
    (mvPolynomialHomogeneousExpansion φ q).coeff k = φ (MvPolynomial.homogeneousComponent k q) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [mvPolynomialHomogeneousExpansion_of_isHomogeneous φ (MvPolynomial.homogeneousComponent_isHomogeneous _ q),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_one_mvPolynomialHomogeneousExpansion (q : MvPolynomial (Fin N) A) : (mvPolynomialHomogeneousExpansion φ q).eval 1 = φ q := by
  have : (Polynomial.evalRingHom (1 : S)).comp (mvPolynomialHomogeneousExpansion φ) = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPolynomialHomogeneousExpansion]
    · intro i
      simp [mvPolynomialHomogeneousExpansion]
  exact congrArg (fun g : MvPolynomial (Fin N) A →+* S => g q) this

variable (hφ : Function.Surjective φ)
  (hhom : (RingHom.ker φ.toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A))

noncomputable def homogeneousExpansion : S →+* Polynomial S :=
  (Ideal.Quotient.lift (RingHom.ker φ.toRingHom) (mvPolynomialHomogeneousExpansion φ) fun q hq => by
    ext k
    rw [coeff_mvPolynomialHomogeneousExpansion, Polynomial.coeff_zero]
    exact homogeneousComponent_mem_of_isHomogeneous _ hhom hq k).comp
    (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ).symm.toRingHom

theorem homogeneousExpansion_apply (q : MvPolynomial (Fin N) A) : homogeneousExpansion φ hφ hhom (φ q) = mvPolynomialHomogeneousExpansion φ q := by
  have e := RingHom.quotientKerEquivOfSurjective_symm_apply (f := φ.toRingHom) hφ q
  simp only [homogeneousExpansion, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  change Ideal.Quotient.lift _ _ _ ((RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ).symm
    (φ.toRingHom q)) = _
  rw [e]
  exact Ideal.Quotient.lift_mk _ _ _

theorem eval_one_homogeneousExpansion (s : S) : (homogeneousExpansion φ hφ hhom s).eval 1 = s := by
  obtain ⟨q, rfl⟩ := hφ s
  rw [homogeneousExpansion_apply, eval_one_mvPolynomialHomogeneousExpansion]

end

section

attribute [local instance] Polynomial.algebra

variable {A : Type u} [CommRing A] {N : ℕ} {S : Type u} [CommRing S] [IsDomain S] [Algebra A S]
  (φ : MvPolynomial (Fin N) A →ₐ[A] S)

theorem exists_isHomogeneous_coeff_mul_pow_eq {K : Type u} [Field K] (ι : S →+* K) (y : ℕ → K) (qa qb : MvPolynomial (Fin N) A) (β : ℕ)
    (hlow : ∀ j < β, φ (MvPolynomial.homogeneousComponent j qb) = 0)
    (hid : ∀ k, ∑ i ∈ Finset.range (k + 1), y i * ι (φ (MvPolynomial.homogeneousComponent (k - i) qb)) =
      ι (φ (MvPolynomial.homogeneousComponent k qa))) :
    ∀ n, ∃ h : MvPolynomial (Fin N) A, h.IsHomogeneous (n + (n + 1) * β) ∧
      y n * ι (φ (MvPolynomial.homogeneousComponent β qb)) ^ (n + 1) = ι (φ h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  choose! H hH hHe using IH
  set hb := MvPolynomial.homogeneousComponent β qb with hbdef
  set bb : ℕ → K := fun j => ι (φ (MvPolynomial.homogeneousComponent j qb)) with hbb
  have h1 := hid (n + β)
  rw [show n + β + 1 = (n + 1) + β by omega, Finset.sum_range_add] at h1
  have h2 : ∑ x ∈ Finset.range β, y (n + 1 + x) *
      ι (φ (MvPolynomial.homogeneousComponent (n + β - (n + 1 + x)) qb)) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [hlow _ (by simp only [Finset.mem_range] at hx; omega), map_zero, mul_zero]
  rw [h2, add_zero, Finset.sum_range_succ, Nat.add_sub_cancel_left] at h1
  refine ⟨MvPolynomial.homogeneousComponent (n + β) qa * hb ^ n -
    ∑ i ∈ Finset.range n, H i * MvPolynomial.homogeneousComponent (n + β - i) qb * hb ^ (n - 1 - i), ?_, ?_⟩
  · rw [← MvPolynomial.mem_homogeneousSubmodule]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun i hi => ?_)
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      have := (MvPolynomial.homogeneousComponent_isHomogeneous (n + β) qa).mul
        ((MvPolynomial.homogeneousComponent_isHomogeneous β qb).pow n)
      convert this using 1
      ring
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      have hi' := Finset.mem_range.1 hi
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hi'
      have := ((hH i hi').mul (MvPolynomial.homogeneousComponent_isHomogeneous (i + r + 1 + β - i) qb)).mul
        ((MvPolynomial.homogeneousComponent_isHomogeneous β qb).pow (i + r + 1 - 1 - i))
      convert this using 1
      rw [show i + r + 1 + β - i = r + 1 + β by omega, show i + r + 1 - 1 - i = r by omega]
      ring
  · rw [map_sub, map_sub, map_sum, map_sum]
    have h3 : ∀ i ∈ Finset.range n, ι (φ (H i * MvPolynomial.homogeneousComponent (n + β - i) qb *
        hb ^ (n - 1 - i))) = y i * ι (φ (MvPolynomial.homogeneousComponent (n + β - i) qb)) *
          ι (φ hb) ^ n := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, ← hHe i hi']
      have hpow : ι (φ hb) ^ n = ι (φ hb) ^ (i + 1) * ι (φ hb) ^ (n - 1 - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, map_mul, map_mul, map_pow, map_pow, ← h1]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

theorem integralClosureSpannedByHomogeneousFractions : IntegralClosureSpannedByHomogeneousFractions.{u} := by
  intro A _ N S _ _ _ φ hφ hhom x hx
  classical
  let ι : S →+* FractionRing S := algebraMap S (FractionRing S)
  let e' : S →+* Polynomial (FractionRing S) := (Polynomial.mapRingHom ι).comp (homogeneousExpansion φ hφ hhom)
  have he'1 : ∀ s, (e' s).eval 1 = ι s := fun s => by
    simp only [e', RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.eval_one_map, eval_one_homogeneousExpansion]
  have he'inj : Function.Injective e' := fun s t h =>
    IsFractionRing.injective S (FractionRing S) (by rw [← he'1, ← he'1, h])
  have hinjL : Function.Injective ((algebraMap (Polynomial (FractionRing S))
      (FractionRing (Polynomial (FractionRing S)))).comp e') :=
    (IsFractionRing.injective _ _).comp he'inj
  let εK : FractionRing S →+* FractionRing (Polynomial (FractionRing S)) := IsFractionRing.lift hinjL
  have hεK : ∀ s, εK (ι s) = algebraMap (Polynomial (FractionRing S)) _ (e' s) :=
    fun s => IsFractionRing.lift_algebraMap hinjL s
  have hcomp : (algebraMap (Polynomial (FractionRing S)) (FractionRing (Polynomial (FractionRing S)))).comp e' =
      εK.comp ι := RingHom.ext fun s => (hεK s).symm
  have h2 : IsIntegral (Polynomial (FractionRing S)) (εK x) :=
    IsIntegral.map_of_comp_eq e' εK hcomp hx
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : IsIntegral (Polynomial S) f := by
    obtain ⟨p, hpm, hp⟩ := (hx : IsIntegral S x)
    refine ⟨p.map (homogeneousExpansion φ hφ hhom), hpm.map _, ?_⟩
    apply IsFractionRing.injective (Polynomial (FractionRing S)) (FractionRing (Polynomial (FractionRing S)))
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hf]
    have e2 : ((algebraMap (Polynomial (FractionRing S)) (FractionRing (Polynomial (FractionRing S)))).comp
        (algebraMap (Polynomial S) (Polynomial (FractionRing S)))).comp (homogeneousExpansion φ hφ hhom) = εK.comp ι := hcomp
    rw [e2, ← Polynomial.hom_eval₂, hp, map_zero]
  have hcoef : ∀ n, IsIntegral S (f.coeff n) := Polynomial.isIntegral_iff_isIntegral_coeff.1 h3
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb0 : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfb : f * e' b = e' a := by
    apply IsFractionRing.injective (Polynomial (FractionRing S)) (FractionRing (Polynomial (FractionRing S)))
    rw [map_mul, hf, ← hεK, ← hεK, ← map_mul, div_mul_cancel₀ _ hb0]
  have hev : f.eval 1 = ι a / ι b := by
    have := congrArg (Polynomial.eval 1) hfb
    rw [Polynomial.eval_mul, he'1, he'1] at this
    exact eq_div_of_mul_eq hb0 this
  rw [← hev, Polynomial.eval_eq_sum_range]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [one_pow, mul_one]
  refine Submodule.subset_span ⟨hcoef n, ?_⟩
  obtain ⟨qa, rfl⟩ := hφ a
  obtain ⟨qb, rfl⟩ := hφ b
  have hbne : ∃ j, φ (MvPolynomial.homogeneousComponent j qb) ≠ 0 := by
    by_contra h
    push Not at h
    apply hb0
    rw [← MvPolynomial.sum_homogeneousComponent qb, map_sum, Finset.sum_eq_zero (fun j _ => h j), map_zero]
  have hce : ∀ (q : MvPolynomial (Fin N) A) (j : ℕ),
      (e' (φ q)).coeff j = ι (φ (MvPolynomial.homogeneousComponent j q)) := by
    intro q j
    simp only [e', RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map, homogeneousExpansion_apply,
      coeff_mvPolynomialHomogeneousExpansion]
  have hid : ∀ k, ∑ i ∈ Finset.range (k + 1),
      f.coeff i * ι (φ (MvPolynomial.homogeneousComponent (k - i) qb)) =
        ι (φ (MvPolynomial.homogeneousComponent k qa)) := by
    intro k
    have := congrArg (fun p => Polynomial.coeff p k) hfb
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp only [hce] at this
    exact this
  obtain ⟨h, hh, hhe⟩ := exists_isHomogeneous_coeff_mul_pow_eq φ ι f.coeff qa qb (Nat.find hbne)
    (fun j hj => not_not.1 (Nat.find_min hbne hj)) hid n
  refine ⟨n + (n + 1) * Nat.find hbne, Nat.find hbne * (n + 1), h,
    MvPolynomial.homogeneousComponent (Nat.find hbne) qb ^ (n + 1), hh,
    (MvPolynomial.homogeneousComponent_isHomogeneous _ qb).pow (n + 1), ?_, ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (Nat.find_spec hbne)
  · rw [map_pow, map_pow]
    exact hhe

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
