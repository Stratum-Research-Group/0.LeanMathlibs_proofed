import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.LimitLemma.InitialFactorHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.SeparableDegree
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Separable

noncomputable section

namespace LargeCharacteristic

theorem initialFactor_isHomogeneous_of_mul {σ k : Type*} [Fintype σ] [Field k] (w : σ → ℝ)
    (t d : ℝ) (G H : Polynomial (MvPolynomial σ k)) (hGH : G * H ≠ 0)
    (hom : ∀ i, ∀ β ∈ ((G * H).coeff i).support, exponentWeight w β + i * t = d) :
    ∃ d1 : ℝ, ∀ i, ∀ β ∈ (G.coeff i).support, exponentWeight w β + i * t = d1 := by
  exact initialFactorHomogeneous_of_mul w t d G H hGH hom

section InitialFactorInseparable

open Polynomial

private theorem initialFactor_hasseDeriv_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (F : R[X]) :
    hasseDeriv n (F.map f) = (hasseDeriv n F).map f := by
  ext m
  simp [hasseDeriv_coeff, coeff_map]

private theorem initialFactor_le_rootMultiplicity {R L : Type*} [CommRing R] [Field L]
    (ψ : R →+* L) (x : L) (F : R[X]) (hF : F.map ψ ≠ 0) (kmin : ℕ)
    (hroot : ∀ i < kmin, (hasseDeriv i F).eval₂ ψ x = 0) :
    kmin ≤ (F.map ψ).rootMultiplicity x := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  refine le_natTrailingDegree (fun h => hF (by simpa using h)) ?_
  intro m hm
  rw [taylor_coeff, initialFactor_hasseDeriv_map, eval_map]
  exact hroot m hm

private theorem initialFactor_rootMultiplicity_pow {L : Type*} [Field L] (x : L) (m : L[X])
    (hm : m ≠ 0) (j : ℕ) : (m ^ j).rootMultiplicity x = j * m.rootMultiplicity x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hm) hm), ih]
    ring

private theorem initialFactor_isPrimitive_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] {P : R[X]} (hP : P.IsPrimitive) (j : ℕ) : (P ^ j).IsPrimitive := by
  let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact ih.mul hP

private theorem initialFactor_core {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type*} [Field L] (ψ : R →+* L) (hψ : Function.Injective ψ) (x : L) (hx : x ≠ 0)
    (F : R[X]) (hF : F ≠ 0) (kmin : ℕ)
    (hroot : ∀ i < kmin, (hasseDeriv i F).eval₂ ψ x = 0)
    (hdeg : F.natDegree < 2 * kmin) :
    ∃ (A B : R) (e kk : ℕ) (Ps : R[X]),
      B ≠ 0 ∧ A ≠ 0 ∧ IsRelPrime A B ∧
      F = (C B * X ^ (p ^ e) - C A) ^ kk * Ps ∧
      (C B * X ^ (p ^ e) - C A).eval₂ ψ x = 0 ∧
      Ps.eval₂ ψ x ≠ 0 ∧ kmin ≤ kk * p ^ e ∧ kk * p ^ e ≤ F.natDegree ∧
      (1 ≤ e → ¬ ∃ f : K, f ^ p = algebraMap R K A / algebraMap R K B) := by
  classical
  let _ : Algebra K L := (IsFractionRing.lift hψ : K →+* L).toAlgebra
  have hφ : ∀ r, algebraMap K L (algebraMap R K r) = ψ r := fun r =>
    IsFractionRing.lift_algebraMap hψ r
  have hcomp : (algebraMap K L).comp (algebraMap R K) = ψ := RingHom.ext hφ
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  have hk1 : 0 < kmin := by omega
  have hFK0 : F.map (algebraMap R K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hF
  have hFL : (F.map (algebraMap R K)).map (algebraMap K L) = F.map ψ := by
    rw [Polynomial.map_map, hcomp]
  have hFL0 : F.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hF
  have hmult : kmin ≤ (F.map ψ).rootMultiplicity x :=
    initialFactor_le_rootMultiplicity ψ x F hFL0 kmin hroot
  have hrootF : aeval x (F.map (algebraMap R K)) = 0 := by
    have h1 : 0 < (F.map ψ).rootMultiplicity x := lt_of_lt_of_le hk1 hmult
    rw [rootMultiplicity_pos hFL0] at h1
    rw [aeval_def, eval₂_eq_eval_map, hFL]
    exact h1
  have hint : IsIntegral K x :=
    isAlgebraic_iff_isIntegral.mp ⟨_, hFK0, hrootF⟩
  have hmirr : Irreducible (minpoly K x) := minpoly.irreducible hint
  have hmmon : (minpoly K x).Monic := minpoly.monic hint
  have hmdeg : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  have hm0 : minpoly K x ≠ 0 := hmmon.ne_zero
  obtain ⟨g, hgsep, e, hge⟩ := hmirr.hasSeparableContraction p
  have hq : 0 < p ^ e := pow_pos hp.out.pos e
  have hex : ∃ j, ¬ minpoly K x ^ (j + 1) ∣ F.map (algebraMap R K) := by
    refine ⟨(F.map (algebraMap R K)).natDegree, fun h => ?_⟩
    have h1 := natDegree_le_of_dvd h hFK0
    rw [hmmon.natDegree_pow] at h1
    nlinarith
  obtain ⟨j, hj1, hj2⟩ : ∃ j, minpoly K x ^ j ∣ F.map (algebraMap R K) ∧
      ¬ minpoly K x ^ (j + 1) ∣ F.map (algebraMap R K) := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have h1 := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e1 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e1] at h1
      exact not_not.mp h1
  obtain ⟨G, hG⟩ := hj1
  have hGndvd : ¬ minpoly K x ∣ G := by
    rintro ⟨H, hH⟩
    exact hj2 ⟨H, by rw [hG, hH, pow_succ]; ring⟩
  have hGx : aeval x G ≠ 0 := fun h => hGndvd (minpoly.dvd K x h)
  have hG0 : G ≠ 0 := by rintro rfl; simp at hGx
  have hmL0 : (minpoly K x).map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hm0
  have hGL : ¬ (G.map (algebraMap K L)).IsRoot x := by
    rw [IsRoot, eval_map, ← aeval_def]; exact hGx
  have hmultm : ((minpoly K x).map (algebraMap K L)).rootMultiplicity x ≤ p ^ e := by
    have : CharP L p := charP_of_injective_ringHom hψ p
    rw [← hge, map_expand, rootMultiplicity_expand_pow]
    have h1 := rootMultiplicity_le_one_of_separable (hgsep.map (f := algebraMap K L)) (x ^ p ^ e)
    calc _ ≤ p ^ e * 1 := Nat.mul_le_mul_left _ h1
      _ = p ^ e := mul_one _
  have hFeq : F.map ψ = ((minpoly K x).map (algebraMap K L)) ^ j * G.map (algebraMap K L) := by
    rw [← hFL, hG, Polynomial.map_mul, Polynomial.map_pow]
  have hkj : kmin ≤ j * p ^ e := by
    have h1 := hmult
    rw [hFeq, rootMultiplicity_mul (by rw [← hFeq]; exact hFL0),
      initialFactor_rootMultiplicity_pow x _ hmL0, rootMultiplicity_eq_zero hGL, add_zero] at h1
    calc kmin ≤ _ := h1
      _ ≤ j * p ^ e := Nat.mul_le_mul_left _ hmultm
  have hdegF : (F.map (algebraMap R K)).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) F
  have hdegm : (minpoly K x).natDegree = g.natDegree * p ^ e := by
    rw [← hge, natDegree_expand]
  have hdegsum : F.natDegree = j * (minpoly K x).natDegree + G.natDegree := by
    rw [← hdegF, hG, natDegree_mul (pow_ne_zero _ hm0) hG0, hmmon.natDegree_pow]
  have hg1 : g.natDegree = 1 := by
    have hpos : 0 < g.natDegree := by
      rcases Nat.eq_zero_or_pos g.natDegree with h | h
      · rw [h, zero_mul] at hdegm; omega
      · exact h
    have h2 : j * p ^ e * g.natDegree < j * p ^ e * 2 := by
      rw [hdegm] at hdegsum; nlinarith
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hgmon : g.Monic := by
    have h1 := leadingCoeff_expand (R := K) (f := g) hq
    rw [hge] at h1
    rw [Monic, ← h1]; exact hmmon
  have hgform : g = X + C (g.coeff 0) := by
    have h1 := eq_X_add_C_of_natDegree_le_one (p := g) hg1.le
    have h2 : g.coeff 1 = 1 := by
      have h3 := hgmon.leadingCoeff
      rwa [leadingCoeff, hg1] at h3
    rw [h2, C_1, one_mul] at h1
    exact h1
  have hmform : minpoly K x = X ^ p ^ e - C (-g.coeff 0) := by
    rw [← hge, hgform, map_add, expand_X, expand_C, map_neg, sub_neg_eq_add]
    simp
  set a : K := -g.coeff 0 with ha
  have hxa : x ^ p ^ e = algebraMap K L a := by
    have h1 := minpoly.aeval K x
    rw [hmform, map_sub, map_pow, aeval_X, aeval_C] at h1
    exact sub_eq_zero.mp h1
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxa
    exact hx ((pow_eq_zero_iff hq.ne').mp hxa)
  obtain ⟨A, ⟨B, hBmem⟩, hrel, hAB⟩ := IsFractionRing.exists_reduced_fraction R a
  have hB0 : B ≠ 0 := nonZeroDivisors.ne_zero hBmem
  have hBK : algebraMap R K B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hBmem
  rw [IsFractionRing.mk'_eq_div] at hAB
  have hAB' : algebraMap R K A / algebraMap R K B = a := hAB
  have hAK : algebraMap R K A = algebraMap R K B * a := by
    rw [← hAB']; field_simp
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hAB'
    exact ha0 hAB'.symm
  have hqne : p ^ e ≠ 0 := hq.ne'
  have hPmap : (C B * X ^ p ^ e - C A).map (algebraMap R K) =
      C (algebraMap R K B) * minpoly K x := by
    rw [hmform, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_C,
      hAK, mul_sub, C_mul]
  have hPprim : (C B * X ^ p ^ e - C A).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr (p ^ e)
    have h2 := hr 0
    simp [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, hqne.symm, hp.out.ne_zero] at h1 h2
    exact hrel h2 h1
  have hdvd : (C B * X ^ p ^ e - C A) ^ j ∣ F := by
    apply (initialFactor_isPrimitive_pow hPprim j).dvd_of_fraction_map_dvd_fraction_map (K := K)
    rw [Polynomial.map_pow, hPmap, hG, mul_pow]
    refine ⟨C ((algebraMap R K B)⁻¹) ^ j * G, ?_⟩
    have hb : C (algebraMap R K B) ^ j * C ((algebraMap R K B)⁻¹) ^ j = 1 := by
      rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hBK, C_1, one_pow]
    linear_combination (-(minpoly K x ^ j * G)) * hb
  obtain ⟨Ps, hPs⟩ := hdvd
  refine ⟨A, B, e, j, Ps, hB0, hA0, hrel, hPs, ?_, ?_, hkj, ?_, ?_⟩
  · have h1 : (C B * X ^ p ^ e - C A).eval₂ ψ x =
        ((C B * X ^ p ^ e - C A).map (algebraMap R K)).eval₂ (algebraMap K L) x := by
      rw [eval₂_map, hcomp]
    rw [h1, hPmap, eval₂_mul, eval₂_C, ← aeval_def, minpoly.aeval, mul_zero]
  · intro h0
    apply hGx
    have hFK2 : F.map (algebraMap R K) =
        C (algebraMap R K B) ^ j * minpoly K x ^ j * Ps.map (algebraMap R K) := by
      rw [hPs, Polynomial.map_mul, Polynomial.map_pow, hPmap, mul_pow]
    have hGeq : G = C (algebraMap R K B) ^ j * Ps.map (algebraMap R K) := by
      apply mul_left_cancel₀ (pow_ne_zero j hm0)
      rw [← hG, hFK2]; ring
    rw [hGeq, aeval_def, eval₂_mul, eval₂_pow, eval₂_C, eval₂_map, hcomp, h0, mul_zero]
  · rw [hdegsum, hdegm, hg1, one_mul]
    exact Nat.le_add_right _ _
  · rintro he ⟨f, hf⟩
    rw [hAB'] at hf
    have hq' : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hfac : minpoly K x = (X ^ p ^ (e - 1) - C f) ^ p := by
      rw [sub_pow_char, ← pow_mul, ← hq', ← C_pow, hf, hmform]
    have hh : ¬ IsUnit (X ^ p ^ (e - 1) - C f : K[X]) := by
      intro hu
      have h1 := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_pow_sub_C] at h1
      exact (pow_pos hp.out.pos _).ne' h1
    have hsplit : minpoly K x =
        (X ^ p ^ (e - 1) - C f) * (X ^ p ^ (e - 1) - C f) ^ (p - 1) := by
      rw [hfac, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
    rcases hmirr.isUnit_or_isUnit hsplit with h | h
    · exact hh h
    · exact hh ((isUnit_pow_iff (by have := hp.out.two_le; omega : p - 1 ≠ 0)).mp h)

end InitialFactorInseparable

theorem initialFactor_exists_purelyInseparable {σ k : Type*} [Fintype σ] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {Ga : Type*} [CommRing Ga] [IsDomain Ga]
    (ι : MvPolynomial σ k →+* Ga) (hι : Function.Injective ι) (ph : Ga) (hph : ph ≠ 0)
    (F : Polynomial (MvPolynomial σ k)) (hF : F ≠ 0) (kmin : ℕ)
    (hroot : ∀ i < kmin, (Polynomial.hasseDeriv i F).eval₂ ι ph = 0)
    (hdeg : F.natDegree < 2 * kmin) :
    ∃ (A B : MvPolynomial σ k) (e kk : ℕ) (Ps : Polynomial (MvPolynomial σ k)),
      B ≠ 0 ∧ A ≠ 0 ∧ IsRelPrime A B ∧
      F = (Polynomial.C B * Polynomial.X ^ (p ^ e) - Polynomial.C A) ^ kk * Ps ∧
      (Polynomial.C B * Polynomial.X ^ (p ^ e) - Polynomial.C A).eval₂ ι ph = 0 ∧
      Ps.eval₂ ι ph ≠ 0 ∧ kmin ≤ kk * p ^ e ∧ kk * p ^ e ≤ F.natDegree ∧
      (1 ≤ e → ¬ ∃ f : FractionRing (MvPolynomial σ k),
        f ^ p = algebraMap _ _ A / algebraMap _ _ B) := by
  have hinj : Function.Injective (algebraMap Ga (FractionRing Ga)) :=
    IsFractionRing.injective Ga (FractionRing Ga)
  have hψ : Function.Injective ((algebraMap Ga (FractionRing Ga)).comp ι) := hinj.comp hι
  have hx : algebraMap Ga (FractionRing Ga) ph ≠ 0 := fun h => hph (hinj (by rw [h, map_zero]))
  have hroot' : ∀ i < kmin, (Polynomial.hasseDeriv i F).eval₂
      ((algebraMap Ga (FractionRing Ga)).comp ι) (algebraMap Ga (FractionRing Ga) ph) = 0 := by
    intro i hi
    rw [← Polynomial.hom_eval₂, hroot i hi, map_zero]
  obtain ⟨A, B, e, kk, Ps, hB, hA, hrel, hF', hP, hPs, h1, h2, h3⟩ :=
    initialFactor_core p (K := FractionRing (MvPolynomial σ k)) _ hψ _ hx F hF kmin hroot' hdeg
  refine ⟨A, B, e, kk, Ps, hB, hA, hrel, hF', ?_, ?_, h1, h2, h3⟩
  · apply hinj
    rw [Polynomial.hom_eval₂, hP, map_zero]
  · intro h0
    apply hPs
    rw [← Polynomial.hom_eval₂, h0, map_zero]

end LargeCharacteristic

end
