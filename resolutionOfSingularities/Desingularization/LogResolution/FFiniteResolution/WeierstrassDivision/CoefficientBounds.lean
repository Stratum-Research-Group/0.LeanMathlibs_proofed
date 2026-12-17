import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

theorem exists_koszul_relation_of_regular {R : Type*} [CommRing R] : ∀ (n : ℕ) (x : Fin n → R),
    (∀ k : Fin n, ∀ r : R, r * x k ∈ Ideal.span (x '' Set.Iio k) → r ∈ Ideal.span (x '' Set.Iio k)) →
    ∀ q : Fin n → R, ∑ i, q i * x i = 0 → ∃ a : Fin n → Fin n → R, ∀ i, q i = ∑ j, (a i j - a j i) * x j := by
  intro n
  induction n with
  | zero => intro x _ q _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro x hreg q hq
    have himg : ∀ k : Fin n, x '' Set.Iio (Fin.castSucc k) = (x ∘ Fin.castSucc) '' Set.Iio k := by
      intro k; ext z; constructor
      · rintro ⟨j, hj, rfl⟩
        have hjl : j ≠ Fin.last n := by
          intro h; subst h; exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last k).le)
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
        exact ⟨i, Fin.castSucc_lt_castSucc_iff.mp hj, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.mpr hi, rfl⟩
    have hlast : x '' Set.Iio (Fin.last n) = Set.range (x ∘ Fin.castSucc) := by
      ext z; constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.lt_last_iff_ne_last.mp hj)
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, rfl⟩
    rw [Fin.sum_univ_castSucc] at hq
    have hmem : q (Fin.last n) * x (Fin.last n) ∈ Ideal.span (x '' Set.Iio (Fin.last n)) := by
      rw [hlast]
      have : q (Fin.last n) * x (Fin.last n) = ∑ i : Fin n, (-q (Fin.castSucc i)) * (x ∘ Fin.castSucc) i := by
        simp only [Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
        linear_combination hq
      rw [this]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h2 := hreg (Fin.last n) _ hmem
    rw [hlast, Ideal.mem_span_range_iff_exists_fun] at h2
    obtain ⟨b, hb⟩ := h2
    obtain ⟨a', ha'⟩ := ih (x ∘ Fin.castSucc)
      (fun k r hr => by rw [← himg] at hr ⊢; exact hreg (Fin.castSucc k) r hr)
      (fun i => q (Fin.castSucc i) + b i * x (Fin.last n)) (by
        simp only [Function.comp_apply, smul_eq_mul] at hb ⊢
        have : ∑ i : Fin n, (q (Fin.castSucc i) + b i * x (Fin.last n)) * x (Fin.castSucc i) =
            ∑ i : Fin n, q (Fin.castSucc i) * x (Fin.castSucc i) + x (Fin.last n) * ∑ i : Fin n, b i * x (Fin.castSucc i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hb]; linear_combination hq)
    refine ⟨fun i j => Fin.lastCases (Fin.lastCases 0 (fun j' => b j') j)
      (fun i' => Fin.lastCases 0 (fun j' => a' i' j') j) i, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero, sub_self, zero_mul,
        add_zero]
      simp only [smul_eq_mul, Function.comp_apply] at hb
      exact hb.symm
    · simp only [Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, zero_sub]
      have := ha' i'
      simp only [Function.comp_apply] at this
      rw [← this]; ring

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

variable {k : Type*} [CommRing k] {e : ℕ}

theorem mem_span_C_X_Iio_of_mul_C_X_mem (k' : Fin e) (r : MvPolynomial (Fin e) (MvPolynomial (Fin e) k))
    (hr : r * C (X k') ∈ Ideal.span ((fun j => (C (X j) : MvPolynomial (Fin e) (MvPolynomial (Fin e) k))) '' Set.Iio k')) :
    r ∈ Ideal.span ((fun j => (C (X j) : MvPolynomial (Fin e) (MvPolynomial (Fin e) k))) '' Set.Iio k') := by
  have hspan : Ideal.span ((fun j => (C (X j) : MvPolynomial (Fin e) (MvPolynomial (Fin e) k))) '' Set.Iio k') =
      Ideal.map C (Ideal.span (X '' Set.Iio k')) := by
    rw [Ideal.map_span, Set.image_image]
  rw [hspan, MvPolynomial.mem_map_C_iff] at hr ⊢
  intro m
  have h := hr m
  rw [mul_comm, coeff_C_mul, mul_comm] at h
  rw [mem_ideal_span_X_image] at h ⊢
  intro n hn
  have : n + Finsupp.single k' 1 ∈ (coeff m r * X k').support := by
    rw [mem_support_iff, coeff_mul_X]; exact mem_support_iff.mp hn
  obtain ⟨i, hi, hne⟩ := h _ this
  refine ⟨i, hi, ?_⟩
  have hik : k' ≠ i := (ne_of_lt (Set.mem_Iio.mp hi)).symm
  simpa [Finsupp.single_apply, hik] using hne

noncomputable def polySubVar (P0 : Fin e → MvPolynomial (Fin e) k) (i : Fin e) : MvPolynomial (Fin e) (MvPolynomial (Fin e) k) :=
  map C (P0 i) - C (X i)

noncomputable def involutionSubVar (P0 : Fin e → MvPolynomial (Fin e) k) :
    MvPolynomial (Fin e) (MvPolynomial (Fin e) k) →+* MvPolynomial (Fin e) (MvPolynomial (Fin e) k) :=
  eval₂Hom (aeval (R := k) (fun i => polySubVar P0 i)).toRingHom X

theorem involutionSubVar_C (P0 : Fin e → MvPolynomial (Fin e) k) (r : MvPolynomial (Fin e) k) :
    involutionSubVar P0 (C r) = aeval (R := k) (fun i => polySubVar P0 i) r := by simp [involutionSubVar]

theorem involutionSubVar_X (P0 : Fin e → MvPolynomial (Fin e) k) (i : Fin e) : involutionSubVar P0 (X i) = X i := by simp [involutionSubVar]

theorem involutionSubVar_C_C (P0 : Fin e → MvPolynomial (Fin e) k) (c : k) : involutionSubVar P0 (C (C c)) = C (C c) := by
  rw [involutionSubVar_C, aeval_C]; rfl

theorem involutionSubVar_map_C (P0 : Fin e → MvPolynomial (Fin e) k) (p : MvPolynomial (Fin e) k) :
    involutionSubVar P0 (map C p) = map C p := by
  have : (involutionSubVar P0).comp (map C) = map C := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [involutionSubVar_C_C]
    · intro i; simp [involutionSubVar_X]
  exact RingHom.congr_fun this p

theorem involutionSubVar_polySubVar (P0 : Fin e → MvPolynomial (Fin e) k) (i : Fin e) : involutionSubVar P0 (polySubVar P0 i) = C (X i) := by
  have h1 : involutionSubVar P0 (C (X i)) = polySubVar P0 i := by rw [involutionSubVar_C, aeval_X]
  rw [polySubVar, map_sub, involutionSubVar_map_C, h1, polySubVar]; ring

theorem involutionSubVar_involutionSubVar (P0 : Fin e → MvPolynomial (Fin e) k) (f : MvPolynomial (Fin e) (MvPolynomial (Fin e) k)) :
    involutionSubVar P0 (involutionSubVar P0 f) = f := by
  have : (involutionSubVar P0).comp (involutionSubVar P0) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : ((involutionSubVar P0).comp (involutionSubVar P0)).comp C = (C : MvPolynomial (Fin e) k →+* _) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [involutionSubVar_C_C]
        · intro i
          simp only [RingHom.comp_apply]
          rw [involutionSubVar_C, aeval_X, involutionSubVar_polySubVar]
      simpa using RingHom.congr_fun this r
    · intro i; simp [involutionSubVar_X]
  exact RingHom.congr_fun this f

theorem exists_koszul_relation_polySubVar (P0 : Fin e → MvPolynomial (Fin e) k) (q : Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin e) k))
    (hq : ∑ i, q i * polySubVar P0 i = 0) :
    ∃ a : Fin e → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin e) k), ∀ i, q i = ∑ j, (a i j - a j i) * polySubVar P0 j := by
  have h1 : ∑ i, involutionSubVar P0 (q i) * C (X i) = 0 := by
    have := congrArg (involutionSubVar P0) hq
    simpa [map_sum, map_mul, involutionSubVar_polySubVar] using this
  obtain ⟨a, ha⟩ := exists_koszul_relation_of_regular e (fun i => (C (X i) : MvPolynomial (Fin e) (MvPolynomial (Fin e) k)))
    (fun k' r hr => mem_span_C_X_Iio_of_mul_C_X_mem k' r hr) (fun i => involutionSubVar P0 (q i)) h1
  refine ⟨fun i j => involutionSubVar P0 (a i j), fun i => ?_⟩
  have := congrArg (involutionSubVar P0) (ha i)
  rw [involutionSubVar_involutionSubVar] at this
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_sub, ← involutionSubVar_polySubVar P0 j, involutionSubVar_involutionSubVar]

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

section
variable {k : Type*} [Field k] {e : ℕ}

noncomputable def polySubVarFractionRing (P0 : Fin e → MvPolynomial (Fin e) k) (i : Fin e) :
    MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin e) k)) :=
  map (algebraMap _ _) (polySubVar P0 i)

theorem exists_koszul_relation_polySubVarFractionRing (P0 : Fin e → MvPolynomial (Fin e) k)
    (q : Fin e → MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin e) k))) (hq : ∑ i, q i * polySubVarFractionRing P0 i = 0) :
    ∃ a : Fin e → Fin e → MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin e) k)),
      ∀ i, q i = ∑ j, (a i j - a j i) * polySubVarFractionRing P0 j := by
  classical
  obtain ⟨⟨D, hD⟩, hDint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial (Fin e) k))
    (Finset.univ.biUnion fun i => (q i).coeffs)
  have hD0 : algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD
  have hrange : ∀ i, C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * q i ∈ Set.range (map (σ := Fin e) (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)))) := by
    intro i
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    rw [Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    rw [coeff_C_mul]
    have hn' : coeff n (q i) ≠ 0 := by
      intro h0; rw [mem_support_iff, coeff_C_mul, h0, mul_zero] at hn; exact hn rfl
    have hmem : coeff n (q i) ∈ Finset.univ.biUnion fun i => (q i).coeffs :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, coeff_mem_coeffs _ hn'⟩
    obtain ⟨r, hr⟩ := hDint _ hmem
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  choose Q hQ using hrange
  have hQ0 : ∑ i, Q i * polySubVar P0 i = 0 := by
    apply map_injective (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k))) (IsFractionRing.injective (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)))
    rw [map_sum, map_zero]
    simp only [map_mul, hQ]
    have : ∑ i, C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * q i *
        map (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k))) (polySubVar P0 i) =
        C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * ∑ i, q i * polySubVarFractionRing P0 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [polySubVarFractionRing, mul_assoc]
    rw [this, hq, mul_zero]
  obtain ⟨A, hA⟩ := exists_koszul_relation_polySubVar P0 Q hQ0
  refine ⟨fun i j => C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D)⁻¹ * map (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k))) (A i j), fun i => ?_⟩
  have h1 : q i = C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D)⁻¹ * map (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k))) (Q i) := by
    rw [hQ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hD0, C_1, one_mul]
  rw [h1, hA i, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_sub, polySubVarFractionRing]
  ring

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {e : ℕ}

noncomputable def basisCoordPoly {ι : Type*} (β : Module.Basis ι K F) (l : ι) (p : MvPolynomial (Fin e) F) : MvPolynomial (Fin e) K :=
  ∑ m ∈ p.support, monomial m (β.coord l (coeff m p))

theorem coeff_basisCoordPoly {ι : Type*} (β : Module.Basis ι K F) (l : ι) (p : MvPolynomial (Fin e) F) (n : Fin e →₀ ℕ) :
    coeff n (basisCoordPoly β l p) = β.coord l (coeff n p) := by
  classical
  rw [basisCoordPoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem basisCoordPoly_mul_map_algebraMap {ι : Type*} (β : Module.Basis ι K F) (l : ι) (p : MvPolynomial (Fin e) F) (b : MvPolynomial (Fin e) K) :
    basisCoordPoly β l (p * map (algebraMap K F) b) = basisCoordPoly β l p * b := by
  ext n
  rw [coeff_basisCoordPoly, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_basisCoordPoly, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem basisCoordPoly_sum {ι : Type*} (β : Module.Basis ι K F) (l : ι) (f : Fin e → MvPolynomial (Fin e) F) :
    basisCoordPoly β l (∑ i, f i) = ∑ i, basisCoordPoly β l (f i) := by
  ext n
  rw [coeff_basisCoordPoly, coeff_sum, coeff_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (coeff_basisCoordPoly _ _ _ _).symm

theorem basisCoordPoly_zero {ι : Type*} (β : Module.Basis ι K F) (l : ι) : basisCoordPoly β l (0 : MvPolynomial (Fin e) F) = 0 := by
  ext n; rw [coeff_basisCoordPoly, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply, map_zero]

theorem eq_sum_C_mul_map_basisCoordPoly {ι : Type*} (β : Module.Basis ι K F) (p : MvPolynomial (Fin e) F) (S : Finset ι)
    (hS : ∀ m, (β.repr (coeff m p)).support ⊆ S) :
    p = ∑ l ∈ S, C (β l) * map (algebraMap K F) (basisCoordPoly β l p) := by
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_basisCoordPoly, Module.Basis.coord_apply]
  conv_lhs => rw [← β.linearCombination_repr (coeff m p), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ (hS m) (fun i a => a • β i) (fun i _ => zero_smul K _)]
  exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]

theorem exists_koszul_relation_map_algebraMap (g : Fin e → MvPolynomial (Fin e) K)
    (hK : ∀ q : Fin e → MvPolynomial (Fin e) K, ∑ i, q i * g i = 0 →
      ∃ a : Fin e → Fin e → MvPolynomial (Fin e) K, ∀ i, q i = ∑ j, (a i j - a j i) * g j)
    (q : Fin e → MvPolynomial (Fin e) F) (hq : ∑ i, q i * map (algebraMap K F) (g i) = 0) :
    ∃ a : Fin e → Fin e → MvPolynomial (Fin e) F,
      ∀ i, q i = ∑ j, (a i j - a j i) * map (algebraMap K F) (g j) := by
  classical
  let β := Module.Basis.ofVectorSpace K F
  have hl : ∀ l, ∑ i, basisCoordPoly β l (q i) * g i = 0 := fun l => by
    have := congrArg (basisCoordPoly β l) hq
    rw [basisCoordPoly_sum, basisCoordPoly_zero] at this
    simpa only [basisCoordPoly_mul_map_algebraMap] using this
  choose A hA using fun l => hK _ (hl l)
  let S := Finset.univ.biUnion fun i => (q i).support.biUnion fun m => (β.repr (coeff m (q i))).support
  have hS : ∀ i m, (β.repr (coeff m (q i))).support ⊆ S := by
    intro i m
    by_cases hm : m ∈ (q i).support
    · intro l hl'
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, hm, hl'⟩⟩
    · rw [notMem_support_iff.mp hm, map_zero]; simp
  refine ⟨fun i j => ∑ l ∈ S, C (β l) * map (algebraMap K F) (A l i j), fun i => ?_⟩
  rw [eq_sum_C_mul_map_basisCoordPoly β (q i) S (hS i)]
  have : ∀ j, (∑ l ∈ S, C (β l) * map (algebraMap K F) (A l i j) -
      ∑ l ∈ S, C (β l) * map (algebraMap K F) (A l j i)) * map (algebraMap K F) (g j) =
      ∑ l ∈ S, C (β l) * ((map (algebraMap K F) (A l i j) - map (algebraMap K F) (A l j i)) *
        map (algebraMap K F) (g j)) := by
    intro j; rw [← Finset.sum_sub_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hA l i, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_sub]

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

section
variable {k : Type*} [Field k] {e : ℕ}

theorem exists_sum_mul_polySubVar_eq_C_of_fractionRing (P0 : Fin e → MvPolynomial (Fin e) k)
    (q : Fin e → MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin e) k))) (u : FractionRing (MvPolynomial (Fin e) k))
    (hu : u ≠ 0) (h : ∑ i, q i * polySubVarFractionRing P0 i = C u) :
    ∃ (Q : Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin e) k)) (c : MvPolynomial (Fin e) k),
      c ≠ 0 ∧ ∑ i, Q i * polySubVar P0 i = C c := by
  classical
  obtain ⟨⟨D, hD⟩, hDint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial (Fin e) k))
    (insert u (Finset.univ.biUnion fun i => (q i).coeffs))
  have hD0 : algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD
  have hrange : ∀ i, C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * q i ∈
      Set.range (map (σ := Fin e) (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)))) := by
    intro i
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    rw [Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    rw [coeff_C_mul]
    have hn' : coeff n (q i) ≠ 0 := by
      intro h0; rw [mem_support_iff, coeff_C_mul, h0, mul_zero] at hn; exact hn rfl
    have hmem : coeff n (q i) ∈ insert u (Finset.univ.biUnion fun i => (q i).coeffs) :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, coeff_mem_coeffs _ hn'⟩)
    obtain ⟨r, hr⟩ := hDint _ hmem
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  choose Q hQ using hrange
  obtain ⟨c, hc⟩ := hDint u (Finset.mem_insert_self _ _)
  refine ⟨Q, c, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero, Algebra.smul_def] at hc
    exact mul_ne_zero hD0 hu hc.symm
  · apply map_injective (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)))
      (IsFractionRing.injective (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)))
    rw [map_sum, map_C, hc, Algebra.smul_def]
    simp only [map_mul, hQ]
    have : ∑ i, C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * q i *
        map (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k))) (polySubVar P0 i) =
        C (algebraMap (MvPolynomial (Fin e) k) (FractionRing (MvPolynomial (Fin e) k)) D) * ∑ i, q i * polySubVarFractionRing P0 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [polySubVarFractionRing, mul_assoc]
    rw [this, h, ← C_mul]

noncomputable def evalSubstPoly (P0 : Fin e → MvPolynomial (Fin e) k) :
    MvPolynomial (Fin e) (MvPolynomial (Fin e) k) →+* MvPolynomial (Fin e) k :=
  eval₂Hom (aeval (R := k) P0).toRingHom X

theorem evalSubstPoly_C (P0 : Fin e → MvPolynomial (Fin e) k) (r : MvPolynomial (Fin e) k) :
    evalSubstPoly P0 (C r) = aeval P0 r := by simp [evalSubstPoly]

theorem evalSubstPoly_polySubVar (P0 : Fin e → MvPolynomial (Fin e) k) (i : Fin e) : evalSubstPoly P0 (polySubVar P0 i) = 0 := by
  have hm : ∀ p : MvPolynomial (Fin e) k, evalSubstPoly P0 (map C p) = p := by
    intro p
    have : (evalSubstPoly P0).comp (map C) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalSubstPoly]
      · intro j; simp [evalSubstPoly]
    exact RingHom.congr_fun this p
  rw [polySubVar, map_sub, hm, evalSubstPoly_C, aeval_X, sub_self]

end

section
variable {F : Type*} [Field F] {e : ℕ}

theorem exists_map_subtype_eq_of_coeff_mem (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (hk : ∀ i m, coeff m (P i) ∈ k0) :
    ∃ P0 : Fin e → MvPolynomial (Fin e) k0, ∀ i, map k0.subtype (P0 i) = P i := by
  have : ∀ i, P i ∈ Set.range (map (σ := Fin e) k0.subtype) := by
    intro i
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    rw [Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact ⟨⟨_, hk i n⟩, rfl⟩
  choose P0 hP0 using this
  exact ⟨P0, hP0⟩

theorem map_fractionRingLift_polySubVarFractionRing (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (ybar : Fin e → F)
    (P0 : Fin e → MvPolynomial (Fin e) k0) (hP0 : ∀ i, map k0.subtype (P0 i) = P i)
    (hι : Function.Injective (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom) (i : Fin e) :
    map (IsFractionRing.lift (A := MvPolynomial (Fin e) k0) (K := FractionRing (MvPolynomial (Fin e) k0))
      (g := (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom) hι) (polySubVarFractionRing P0 i) = P i - C (ybar i) := by
  rw [polySubVarFractionRing, map_map]
  have h1 : (IsFractionRing.lift (A := MvPolynomial (Fin e) k0) (K := FractionRing (MvPolynomial (Fin e) k0))
      (g := (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom) hι).comp
      (algebraMap (MvPolynomial (Fin e) k0) (FractionRing (MvPolynomial (Fin e) k0))) =
      (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial (Fin e) k0)) hι x
  rw [h1, polySubVar, map_sub, map_map, map_C]
  have h2 : (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom.comp C = k0.subtype := by
    ext c; simp; rfl
  rw [h2, hP0]
  simp

theorem aeval_injective_of_algebraicIndependent (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (P0 : Fin e → MvPolynomial (Fin e) k0)
    (hP0 : ∀ i, map k0.subtype (P0 i) = P i) (hP : AlgebraicIndependent F P) :
    Function.Injective (aeval P0 : MvPolynomial (Fin e) k0 →ₐ[k0] MvPolynomial (Fin e) k0) := by
  intro c1 c2 h
  have hinj := (algebraicIndependent_iff_injective_aeval).mp hP
  have key : ∀ c, aeval P (map k0.subtype c) = map k0.subtype (aeval P0 c) := by
    intro c
    rw [aeval_def, aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, map_eval₂]
    congr 1
    funext i; exact (hP0 i).symm
  apply map_injective k0.subtype Subtype.val_injective
  apply hinj
  rw [key, key, h]

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

variable {F : Type*} [Field F] {e : ℕ}

noncomputable def fiberIdeal (P : Fin e → MvPolynomial (Fin e) F) (ybar : Fin e → F) : Ideal (MvPolynomial (Fin e) F) :=
  Ideal.span (Set.range fun i => P i - C (ybar i))

theorem exists_koszul_relation_sub_C_of_algebraicIndependent (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (ybar : Fin e → F)
    (hk : ∀ i m, coeff m (P i) ∈ k0) (hy : AlgebraicIndependent k0 ybar)
    (q : Fin e → MvPolynomial (Fin e) F) (hq : ∑ i, q i * (P i - C (ybar i)) = 0) :
    ∃ a : Fin e → Fin e → MvPolynomial (Fin e) F, ∀ i, q i = ∑ j, (a i j - a j i) * (P j - C (ybar j)) := by
  obtain ⟨P0, hP0⟩ := exists_map_subtype_eq_of_coeff_mem k0 P hk
  have hι : Function.Injective (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom :=
    (algebraicIndependent_iff_injective_aeval).mp hy
  letI : Algebra (FractionRing (MvPolynomial (Fin e) k0)) F :=
    (IsFractionRing.lift (A := MvPolynomial (Fin e) k0) (K := FractionRing (MvPolynomial (Fin e) k0))
      (g := (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom) hι).toAlgebra
  have hg : ∀ j, map (algebraMap (FractionRing (MvPolynomial (Fin e) k0)) F) (polySubVarFractionRing P0 j) = P j - C (ybar j) :=
    fun j => map_fractionRingLift_polySubVarFractionRing k0 P ybar P0 hP0 hι j
  obtain ⟨a, ha⟩ := exists_koszul_relation_map_algebraMap (polySubVarFractionRing P0) (exists_koszul_relation_polySubVarFractionRing P0) q (by simp only [hg]; exact hq)
  exact ⟨a, fun i => by rw [ha i]; simp only [hg]⟩

theorem one_notMem_fiberIdeal (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (ybar : Fin e → F)
    (hk : ∀ i m, coeff m (P i) ∈ k0) (hP : AlgebraicIndependent F P) (hy : AlgebraicIndependent k0 ybar) :
    (1 : MvPolynomial (Fin e) F) ∉ fiberIdeal P ybar := by
  classical
  intro h1
  rw [fiberIdeal, Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨P0, hP0⟩ := exists_map_subtype_eq_of_coeff_mem k0 P hk
  have hι : Function.Injective (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom :=
    (algebraicIndependent_iff_injective_aeval).mp hy
  letI : Algebra (FractionRing (MvPolynomial (Fin e) k0)) F :=
    (IsFractionRing.lift (A := MvPolynomial (Fin e) k0) (K := FractionRing (MvPolynomial (Fin e) k0))
      (g := (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom) hι).toAlgebra
  have hg : ∀ j, map (algebraMap (FractionRing (MvPolynomial (Fin e) k0)) F) (polySubVarFractionRing P0 j) = P j - C (ybar j) :=
    fun j => map_fractionRingLift_polySubVarFractionRing k0 P ybar P0 hP0 hι j
  let β := Module.Basis.ofVectorSpace (FractionRing (MvPolynomial (Fin e) k0)) F
  have hr : β.repr 1 ≠ 0 := fun h => one_ne_zero (β.repr.injective (h.trans β.repr.map_zero.symm))
  obtain ⟨l, hl⟩ : ∃ l, β.repr 1 l ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact hr (Finsupp.ext hcon)
  have hK : ∑ i, basisCoordPoly β l (c i) * polySubVarFractionRing P0 i = C (β.coord l 1) := by
    have h2 : ∑ i, c i * map (algebraMap (FractionRing (MvPolynomial (Fin e) k0)) F) (polySubVarFractionRing P0 i) = 1 := by
      simp only [hg]; exact hc
    have := congrArg (basisCoordPoly β l) h2
    rw [basisCoordPoly_sum] at this
    simp only [basisCoordPoly_mul_map_algebraMap] at this
    rw [this]
    ext n
    rw [coeff_basisCoordPoly, coeff_one, coeff_C]
    split_ifs
    · rfl
    · exact (β.coord l).map_zero
  obtain ⟨Q, c0, hc0, hQ⟩ := exists_sum_mul_polySubVar_eq_C_of_fractionRing P0 _ _ (by rwa [Module.Basis.coord_apply]) hK
  have := congrArg (evalSubstPoly P0) hQ
  rw [map_sum] at this
  simp only [map_mul, evalSubstPoly_polySubVar, mul_zero, Finset.sum_const_zero, evalSubstPoly_C] at this
  exact hc0 (aeval_injective_of_algebraicIndependent k0 P P0 hP0 hP (by rw [← this, map_zero]))

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra
open MvPolynomial

variable {F : Type*} [Field F] {e : ℕ}

theorem finite_quotient_fiberIdeal (k0 : Subfield F) (P : Fin e → MvPolynomial (Fin e) F) (ybar : Fin e → F)
    (hk : ∀ i m, coeff m (P i) ∈ k0) (hP : AlgebraicIndependent F P) (hy : AlgebraicIndependent k0 ybar) :
    Module.Finite F (MvPolynomial (Fin e) F ⧸ fiberIdeal P ybar) := by
  classical
  obtain ⟨P0, hP0⟩ := exists_map_subtype_eq_of_coeff_mem k0 P hk
  have hinj := aeval_injective_of_algebraicIndependent k0 P P0 hP0 hP
  have hind : AlgebraicIndependent k0 P0 := algebraicIndependent_iff_injective_aeval.mpr hinj
  have hT : IsTranscendenceBasis k0 P0 :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
  have halg := hT.isAlgebraic
  have hι : Function.Injective (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F) :=
    (algebraicIndependent_iff_injective_aeval).mp hy
  let mk := Ideal.Quotient.mk (fiberIdeal P ybar)
  let ψ : MvPolynomial (Fin e) k0 →+* MvPolynomial (Fin e) F ⧸ fiberIdeal P ybar := mk.comp (map k0.subtype)
  have hψ : ∀ c : MvPolynomial (Fin e) k0,
      ψ (aeval P0 c) = algebraMap F (MvPolynomial (Fin e) F ⧸ fiberIdeal P ybar) (aeval ybar c) := by
    intro c
    have : ψ.comp (aeval P0 : MvPolynomial (Fin e) k0 →ₐ[k0] _).toRingHom =
        (algebraMap F (MvPolynomial (Fin e) F ⧸ fiberIdeal P ybar)).comp
          (aeval ybar : MvPolynomial (Fin e) k0 →ₐ[k0] F).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [ψ, mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
          map_C]
        rfl
      · intro i
        simp only [ψ, mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hP0]
        rw [← Ideal.Quotient.mk_algebraMap, algebraMap_eq]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact RingHom.congr_fun this c
  have hint : ∀ b : Fin e, IsIntegral F (mk (X b)) := by
    intro b
    obtain ⟨p, hp0, hp⟩ := (halg.isAlgebraic (X b) : IsAlgebraic _ (X b))
    have hcoef : ∀ j, ∃ c : MvPolynomial (Fin e) k0, aeval P0 c = (p.coeff j : MvPolynomial (Fin e) k0) := by
      intro j
      have : (p.coeff j : MvPolynomial (Fin e) k0) ∈ (aeval P0 : MvPolynomial (Fin e) k0 →ₐ[k0] _).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff j).2
      obtain ⟨c, hc⟩ := this; exact ⟨c, hc⟩
    choose cc hcc using hcoef
    let p' : Polynomial F := ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (aeval ybar (cc j))
    refine IsAlgebraic.isIntegral ⟨p', ?_, ?_⟩
    · intro h0
      have hd := congrArg (fun r => Polynomial.coeff r p.natDegree) h0
      simp only [p', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq',
        Finset.mem_range, Nat.lt_succ_self, if_true, Polynomial.coeff_zero] at hd
      have h1 : cc p.natDegree = 0 := hι (by rw [hd, map_zero])
      have h2 : (p.coeff p.natDegree : MvPolynomial (Fin e) k0) = 0 := by rw [← hcc, h1, map_zero]
      exact hp0 (Polynomial.leadingCoeff_eq_zero.mp (Subtype.ext h2))
    · have h0 := congrArg ψ hp
      rw [Polynomial.aeval_eq_sum_range, map_sum, map_zero] at h0
      rw [← h0]
      simp only [p', map_sum, Polynomial.aeval_monomial]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hcc, hψ]
      simp [ψ, mk]
  have htop : Algebra.adjoin F (Set.range fun b => mk (X b)) = ⊤ := by
    have : Set.range (fun b => mk (X b)) = (Ideal.Quotient.mkₐ F (fiberIdeal P ybar)) '' Set.range X := by
      ext z; simp [mk, Ideal.Quotient.mkₐ_eq_mk]
    rw [this, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective F _
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := F) (Set.finite_range fun b => mk (X b))
    (by rintro _ ⟨b, rfl⟩; exact hint b)
  rw [htop] at hfin
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := F)).toLinearEquiv

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPolynomial

section

variable {R : Type*} [CommRing R] {e N : ℕ}

abbrev PolyVecProd (R : Type*) [CommRing R] (e N : ℕ) := (Fin e → MvPolynomial (Fin e) R) × (Fin N → R)

abbrev PolyMatrix (R : Type*) [CommRing R] (e : ℕ) := Fin e → Fin e → MvPolynomial (Fin e) R

def linearCombinationMap (F : Fin e → MvPolynomial (Fin e) R) (w : Fin N → MvPolynomial (Fin e) R) :
    PolyVecProd R e N →ₗ[R] MvPolynomial (Fin e) R where
  toFun x := ∑ i, x.1 i * F i + ∑ j, x.2 j • w j
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mul_assoc, smul_eq_mul, mul_smul,
      RingHom.id_apply, ← Finset.smul_sum, smul_add]

def koszulMap (F : Fin e → MvPolynomial (Fin e) R) : PolyMatrix R e →ₗ[R] PolyVecProd R e N where
  toFun a := (fun i => ∑ j, (a i j - a j i) * F j, 0)
  map_add' a b := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    simp only [Pi.add_apply, Prod.fst_add]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c a := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    simp only [Pi.smul_apply, Prod.smul_fst, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← smul_sub, smul_mul_assoc]

lemma linearCombinationMap_apply (F : Fin e → MvPolynomial (Fin e) R) (w : Fin N → MvPolynomial (Fin e) R) (x : PolyVecProd R e N) :
    linearCombinationMap F w x = ∑ i, x.1 i * F i + ∑ j, x.2 j • w j := rfl

lemma koszulMap_apply (F : Fin e → MvPolynomial (Fin e) R) (a : PolyMatrix R e) :
    (koszulMap (N := N) F a) = (fun i => ∑ j, (a i j - a j i) * F j, 0) := rfl

lemma linearCombinationMap_koszulMap (F : Fin e → MvPolynomial (Fin e) R) (w : Fin N → MvPolynomial (Fin e) R) (a : PolyMatrix R e) :
    linearCombinationMap F w (koszulMap F a) = 0 := by
  rw [linearCombinationMap_apply, koszulMap_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_mul, sub_mul,
    Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma koszulMap_sub_koszulMap (F G : Fin e → MvPolynomial (Fin e) R) (a : PolyMatrix R e) :
    koszulMap (N := N) G a - koszulMap F a = koszulMap (G - F) a := by
  rw [koszulMap_apply, koszulMap_apply, koszulMap_apply]
  refine Prod.ext (funext fun i => ?_) (by simp)
  simp only [Prod.fst_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma linearCombinationMap_sub_linearCombinationMap (F G : Fin e → MvPolynomial (Fin e) R) (w : Fin N → MvPolynomial (Fin e) R) (x : PolyVecProd R e N) :
    linearCombinationMap G w x - linearCombinationMap F w x = ∑ i, x.1 i * (G i - F i) := by
  rw [linearCombinationMap_apply, linearCombinationMap_apply]
  simp only [mul_sub, Finset.sum_sub_distrib]; abel

end

section

variable {K : Type*} [Field K] {e : ℕ}

theorem exists_contracting_homotopy (F : Fin e → MvPolynomial (Fin e) K)
    (hfin : Module.Finite K (MvPolynomial (Fin e) K ⧸ Ideal.span (Set.range F)))
    (hkos : ∀ q : Fin e → MvPolynomial (Fin e) K, ∑ i, q i * F i = 0 →
      ∃ a : Fin e → Fin e → MvPolynomial (Fin e) K, ∀ i, q i = ∑ j, (a i j - a j i) * F j) :
    ∃ (N : ℕ) (w : Fin N → MvPolynomial (Fin e) K) (s0 : MvPolynomial (Fin e) K →ₗ[K] PolyVecProd K e N)
      (s1 : PolyVecProd K e N →ₗ[K] PolyMatrix K e),
      (∀ p, linearCombinationMap F w (s0 p) = p) ∧ ∀ x, koszulMap F (s1 x) + s0 (linearCombinationMap F w x) = x := by
  classical
  set I := Ideal.span (Set.range F)
  let mk := (Ideal.Quotient.mkₐ K I).toLinearMap
  let b := Module.finBasis K (MvPolynomial (Fin e) K ⧸ I)
  set N := Module.finrank K (MvPolynomial (Fin e) K ⧸ I)
  let w : Fin N → MvPolynomial (Fin e) K := fun j => (Ideal.Quotient.mk_surjective (b j)).choose
  have hw : ∀ j, mk (w j) = b j := fun j => (Ideal.Quotient.mk_surjective (b j)).choose_spec
  have hmkF : ∀ q : Fin e → MvPolynomial (Fin e) K, mk (∑ i, q i * F i) = 0 := by
    intro q
    change Ideal.Quotient.mk I _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hsurj : LinearMap.range (linearCombinationMap F w) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun p => ?_
    set c := b.repr (mk p)
    have hmem : p - ∑ j, c j • w j ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mk (p - ∑ j, c j • w j) = 0
      simp only [map_sub, map_sum, map_smul, hw]
      rw [b.sum_repr, sub_self]
    obtain ⟨q, hq⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hmem
    exact ⟨(q, c), by rw [linearCombinationMap_apply, hq]; abel⟩
  have hker : ∀ x, linearCombinationMap F w x = 0 → ∃ a, koszulMap F a = x := by
    intro x hx
    have h2 : x.2 = 0 := by
      have h := congrArg mk hx
      rw [linearCombinationMap_apply, map_add, hmkF, zero_add, map_zero] at h
      simp only [map_sum, map_smul, hw] at h
      funext j
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) x.2 h j
    have h1 : ∑ i, x.1 i * F i = 0 := by
      rw [linearCombinationMap_apply, h2] at hx; simpa using hx
    obtain ⟨a, ha⟩ := hkos x.1 h1
    exact ⟨a, Prod.ext (funext fun i => (ha i).symm) h2.symm⟩
  obtain ⟨s0, hs0⟩ := (linearCombinationMap F w).exists_rightInverse_of_surjective hsurj
  have hs0' : ∀ p, linearCombinationMap F w (s0 p) = p := fun p => LinearMap.congr_fun hs0 p
  let π : PolyVecProd K e N →ₗ[K] PolyVecProd K e N := LinearMap.id - s0 ∘ₗ linearCombinationMap F w
  have hπ : ∀ x, π x ∈ LinearMap.range (koszulMap (N := N) F) := by
    intro x
    obtain ⟨a, ha⟩ := hker (π x) (by simp [π, hs0'])
    exact ⟨a, ha⟩
  obtain ⟨t, ht⟩ := ((koszulMap (N := N) F).rangeRestrict).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨N, w, s0, t ∘ₗ π.codRestrict _ hπ, hs0', fun x => ?_⟩
  have h3 : koszulMap (N := N) F (t ⟨π x, hπ x⟩) = π x := by
    simpa using congrArg Subtype.val (LinearMap.congr_fun ht ⟨π x, hπ x⟩)
  change koszulMap (N := N) F (t ⟨π x, hπ x⟩) + _ = x
  rw [h3]; simp [π]

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPolynomial IsUltrametricDist

section

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]

def CoeffBoundedSeries {e : ℕ} (r : ℝ) (f : MvPowerSeries (Fin e) Ω) : Prop := ∀ m, ‖MvPowerSeries.coeff m f‖ ≤ r

def CoeffBoundedPoly {e : ℕ} (r : ℝ) (p : MvPolynomial (Fin e) Ω) : Prop := ∀ m, ‖coeff m p‖ ≤ r

def CoeffBoundedProd {e N : ℕ} (r : ℝ) (x : PolyVecProd Ω e N) : Prop := (∀ i, CoeffBoundedPoly r (x.1 i)) ∧ ∀ j, ‖x.2 j‖ ≤ r

def CoeffBoundedMatrix {e : ℕ} (r : ℝ) (a : PolyMatrix Ω e) : Prop := ∀ i j, CoeffBoundedPoly r (a i j)

variable {e N : ℕ}

section

variable {r s : ℝ}

lemma CoeffBoundedSeries.mono {f : MvPowerSeries (Fin e) Ω} (h : CoeffBoundedSeries r f) (hrs : r ≤ s) : CoeffBoundedSeries s f :=
  fun m => (h m).trans hrs
lemma CoeffBoundedSeries.add {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffBoundedSeries r f) (hg : CoeffBoundedSeries r g) : CoeffBoundedSeries r (f + g) := fun m => by
  rw [map_add]; exact (norm_add_le_max _ _).trans (max_le (hf m) (hg m))
lemma CoeffBoundedSeries.neg {f : MvPowerSeries (Fin e) Ω} (hf : CoeffBoundedSeries r f) : CoeffBoundedSeries r (-f) := fun m => by
  rw [map_neg, norm_neg]; exact hf m
lemma CoeffBoundedSeries.sub {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffBoundedSeries r f) (hg : CoeffBoundedSeries r g) : CoeffBoundedSeries r (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma CoeffBoundedSeries.sum {ι : Type*} (t : Finset ι) (hr : 0 ≤ r) {f : ι → MvPowerSeries (Fin e) Ω}
    (h : ∀ k ∈ t, CoeffBoundedSeries r (f k)) : CoeffBoundedSeries r (∑ k ∈ t, f k) := fun m => by
  rw [map_sum]; exact norm_sum_le_of_forall_le_of_nonneg hr fun k hk => h k hk m
lemma CoeffBoundedSeries.mul (hr : 0 ≤ r) (hs : 0 ≤ s) {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffBoundedSeries r f) (hg : CoeffBoundedSeries s g) :
    CoeffBoundedSeries (r * s) (f * g) := fun m => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun p _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hr

lemma coeffBoundedPoly_iff_coeffBoundedSeries {p : MvPolynomial (Fin e) Ω} : CoeffBoundedPoly r p ↔ CoeffBoundedSeries r (p : MvPowerSeries (Fin e) Ω) := by
  simp only [CoeffBoundedPoly, CoeffBoundedSeries, MvPolynomial.coeff_coe]

lemma CoeffBoundedPoly.mono {p : MvPolynomial (Fin e) Ω} (h : CoeffBoundedPoly r p) (hrs : r ≤ s) : CoeffBoundedPoly s p := fun m => (h m).trans hrs
lemma CoeffBoundedPoly.add {p q : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) (hq : CoeffBoundedPoly r q) : CoeffBoundedPoly r (p + q) := fun m => by
  rw [MvPolynomial.coeff_add_apply]; exact (norm_add_le_max _ _).trans (max_le (hp m) (hq m))
lemma CoeffBoundedPoly.neg {p : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) : CoeffBoundedPoly r (-p) := fun m => by
  rw [MvPolynomial.coeff_neg, norm_neg]; exact hp m
lemma CoeffBoundedPoly.sub {p q : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) (hq : CoeffBoundedPoly r q) : CoeffBoundedPoly r (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
lemma CoeffBoundedPoly.sum {ι : Type*} (t : Finset ι) (hr : 0 ≤ r) {f : ι → MvPolynomial (Fin e) Ω}
    (h : ∀ k ∈ t, CoeffBoundedPoly r (f k)) : CoeffBoundedPoly r (∑ k ∈ t, f k) := fun m => by
  rw [coeff_sum]; exact norm_sum_le_of_forall_le_of_nonneg hr fun k hk => h k hk m
lemma CoeffBoundedPoly.mul (hr : 0 ≤ r) (hs : 0 ≤ s) {p q : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) (hq : CoeffBoundedPoly s q) :
    CoeffBoundedPoly (r * s) (p * q) := by
  rw [coeffBoundedPoly_iff_coeffBoundedSeries, MvPolynomial.coe_mul]; exact (coeffBoundedPoly_iff_coeffBoundedSeries.mp hp).mul hr hs (coeffBoundedPoly_iff_coeffBoundedSeries.mp hq)
lemma CoeffBoundedPoly.smul (hr : 0 ≤ r) {c : Ω} (hc : ‖c‖ ≤ s) {p : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) :
    CoeffBoundedPoly (s * r) (c • p) := fun m => by
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul hc (hp m) (norm_nonneg _) ((norm_nonneg _).trans hc)
lemma CoeffBoundedPoly.zero (hr : 0 ≤ r) : CoeffBoundedPoly r (0 : MvPolynomial (Fin e) Ω) := fun m => by simpa using hr

lemma CoeffBoundedProd.mono {x : PolyVecProd Ω e N} (h : CoeffBoundedProd r x) (hrs : r ≤ s) : CoeffBoundedProd s x :=
  ⟨fun i => (h.1 i).mono hrs, fun j => (h.2 j).trans hrs⟩
lemma CoeffBoundedProd.add {x y : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) (hy : CoeffBoundedProd r y) : CoeffBoundedProd r (x + y) :=
  ⟨fun i => (hx.1 i).add (hy.1 i), fun j => (norm_add_le_max _ _).trans (max_le (hx.2 j) (hy.2 j))⟩
lemma CoeffBoundedProd.neg {x : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) : CoeffBoundedProd r (-x) :=
  ⟨fun i => (hx.1 i).neg, fun j => by simpa using hx.2 j⟩
lemma CoeffBoundedProd.sub {x y : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) (hy : CoeffBoundedProd r y) : CoeffBoundedProd r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma CoeffBoundedProd.zero (hr : 0 ≤ r) : CoeffBoundedProd r (0 : PolyVecProd Ω e N) := ⟨fun i => Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra.CoeffBoundedPoly.zero hr, fun j => by simpa using hr⟩
lemma CoeffBoundedProd.sum {ι : Type*} (t : Finset ι) (hr : 0 ≤ r) {f : ι → PolyVecProd Ω e N}
    (h : ∀ k ∈ t, CoeffBoundedProd r (f k)) : CoeffBoundedProd r (∑ k ∈ t, f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using CoeffBoundedProd.zero hr
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
lemma CoeffBoundedProd.smul (hr : 0 ≤ r) {c : Ω} (hc : ‖c‖ ≤ s) {x : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) : CoeffBoundedProd (s * r) (c • x) :=
  ⟨fun i => (hx.1 i).smul hr hc, fun j => by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul hc (hx.2 j) (norm_nonneg _) ((norm_nonneg _).trans hc)⟩

lemma CoeffBoundedMatrix.add {a b : PolyMatrix Ω e} (ha : CoeffBoundedMatrix r a) (hb : CoeffBoundedMatrix r b) : CoeffBoundedMatrix r (a + b) := fun i j => (ha i j).add (hb i j)
lemma CoeffBoundedMatrix.sum {ι : Type*} (t : Finset ι) (hr : 0 ≤ r) {f : ι → PolyMatrix Ω e}
    (h : ∀ k ∈ t, CoeffBoundedMatrix r (f k)) : CoeffBoundedMatrix r (∑ k ∈ t, f k) := fun i j => by
  simp only [Finset.sum_apply]
  exact Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra.CoeffBoundedPoly.sum t hr fun k hk => h k hk i j
lemma CoeffBoundedMatrix.smul (hr : 0 ≤ r) {c : Ω} (hc : ‖c‖ ≤ s) {a : PolyMatrix Ω e} (ha : CoeffBoundedMatrix r a) : CoeffBoundedMatrix (s * r) (c • a) :=
  fun i j => (ha i j).smul hr hc

lemma coeffBoundedProd_koszulMap (hr : 0 ≤ r) (hs : 0 ≤ s) {E : Fin e → MvPolynomial (Fin e) Ω} (hE : ∀ j, CoeffBoundedPoly s (E j))
    {a : PolyMatrix Ω e} (ha : CoeffBoundedMatrix r a) : CoeffBoundedProd (r * s) (koszulMap (N := N) E a) := by
  rw [koszulMap_apply]
  exact ⟨fun i => CoeffBoundedPoly.sum _ (mul_nonneg hr hs) fun j _ => ((ha i j).sub (ha j i)).mul hr hs (hE j),
    fun j => by simpa using mul_nonneg hr hs⟩

lemma coeffBoundedPoly_sum_mul (hr : 0 ≤ r) (hs : 0 ≤ s) {E : Fin e → MvPolynomial (Fin e) Ω} (hE : ∀ j, CoeffBoundedPoly s (E j))
    {x : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) : CoeffBoundedPoly (r * s) (∑ i, x.1 i * E i) :=
  CoeffBoundedPoly.sum _ (mul_nonneg hr hs) fun i _ => (hx.1 i).mul hr hs (hE i)

end

section

variable (F₁ : Subfield Ω)

def mapSubfieldPoly (p : MvPolynomial (Fin e) F₁) : MvPolynomial (Fin e) Ω := MvPolynomial.map F₁.subtype p

def mapSubfieldProd (x : PolyVecProd F₁ e N) : PolyVecProd Ω e N := (fun i => mapSubfieldPoly F₁ (x.1 i), fun j => ((x.2 j : F₁) : Ω))

def mapSubfieldMatrix (a : PolyMatrix F₁ e) : PolyMatrix Ω e := fun i j => mapSubfieldPoly F₁ (a i j)

variable {F₁}

lemma coeffBoundedPoly_mapSubfieldPoly (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) (p : MvPolynomial (Fin e) F₁) : CoeffBoundedPoly 1 (mapSubfieldPoly F₁ p) := fun m => by
  rw [mapSubfieldPoly, coeff_map]; exact hF _ (coeff m p).2
lemma coeffBoundedProd_mapSubfieldProd (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) (x : PolyVecProd F₁ e N) : CoeffBoundedProd 1 (mapSubfieldProd F₁ x) :=
  ⟨fun i => coeffBoundedPoly_mapSubfieldPoly hF _, fun j => hF _ (x.2 j).2⟩
lemma coeffBoundedMatrix_mapSubfieldMatrix (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) (a : PolyMatrix F₁ e) : CoeffBoundedMatrix 1 (mapSubfieldMatrix F₁ a) := fun i j => coeffBoundedPoly_mapSubfieldPoly hF _

lemma mapSubfieldPoly_add (p q : MvPolynomial (Fin e) F₁) : mapSubfieldPoly F₁ (p + q) = mapSubfieldPoly F₁ p + mapSubfieldPoly F₁ q := map_add _ _ _
lemma mapSubfieldPoly_smul (c : F₁) (p : MvPolynomial (Fin e) F₁) : mapSubfieldPoly F₁ (c • p) = (c : Ω) • mapSubfieldPoly F₁ p := by
  simp [mapSubfieldPoly, smul_eq_C_mul, map_mul, map_C]
lemma mapSubfieldProd_add (x y : PolyVecProd F₁ e N) : mapSubfieldProd F₁ (x + y) = mapSubfieldProd F₁ x + mapSubfieldProd F₁ y := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [mapSubfieldProd, mapSubfieldPoly_add]
lemma mapSubfieldProd_smul (c : F₁) (x : PolyVecProd F₁ e N) : mapSubfieldProd F₁ (c • x) = (c : Ω) • mapSubfieldProd F₁ x := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [mapSubfieldProd, mapSubfieldPoly_smul]

lemma linearCombinationMap_mapSubfield (F : Fin e → MvPolynomial (Fin e) F₁) (w : Fin N → MvPolynomial (Fin e) F₁) (x : PolyVecProd F₁ e N) :
    linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j)) (mapSubfieldProd F₁ x) = mapSubfieldPoly F₁ (linearCombinationMap F w x) := by
  simp only [linearCombinationMap_apply, mapSubfieldProd, mapSubfieldPoly, map_add, map_sum, map_mul, smul_eq_C_mul, map_C]
  rfl

lemma koszulMap_mapSubfield (F : Fin e → MvPolynomial (Fin e) F₁) (a : PolyMatrix F₁ e) :
    koszulMap (N := N) (fun i => mapSubfieldPoly F₁ (F i)) (mapSubfieldMatrix F₁ a) = mapSubfieldProd F₁ (koszulMap F a) := by
  rw [koszulMap_apply, koszulMap_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [mapSubfieldProd, mapSubfieldMatrix, mapSubfieldPoly, map_sum, map_mul, map_sub]
  · simp [mapSubfieldProd]

end

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPolynomial IsUltrametricDist

section

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] {e N : ℕ} {F₁ : Subfield Ω}

lemma linearMap_apply_eq_sum_monomial {V : Type*} [AddCommGroup V] [Module Ω V] (f : MvPolynomial (Fin e) Ω →ₗ[Ω] V)
    (p : MvPolynomial (Fin e) Ω) : f p = ∑ v ∈ p.support, coeff v p • f (monomial v 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

variable (F₁) in
def baseChangeLinearMapPoly (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) : MvPolynomial (Fin e) Ω →ₗ[Ω] PolyVecProd Ω e N :=
  (basisMonomials (Fin e) Ω).constr Ω (fun m => mapSubfieldProd F₁ (s0 (monomial m 1)))

variable (F₁) in
def baseChangeLinearMapProd (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e) : PolyVecProd Ω e N →ₗ[Ω] PolyMatrix Ω e :=
  (∑ i, ((basisMonomials (Fin e) Ω).constr Ω
      (fun m => mapSubfieldMatrix F₁ (s1 (Pi.single i (monomial m 1), 0)))) ∘ₗ LinearMap.proj i).coprod
    ((Pi.basisFun Ω (Fin N)).constr Ω (fun j => mapSubfieldMatrix F₁ (s1 (0, Pi.single j 1))))

lemma basisMonomials_constr_monomial {V : Type*} [AddCommGroup V] [Module Ω V] (g : (Fin e →₀ ℕ) → V) (m : Fin e →₀ ℕ) :
    (basisMonomials (Fin e) Ω).constr Ω g (monomial m 1) = g m := by
  have := (basisMonomials (Fin e) Ω).constr_basis Ω g m
  simpa [coe_basisMonomials] using this

lemma baseChangeLinearMapPoly_monomial (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) (m : Fin e →₀ ℕ) :
    baseChangeLinearMapPoly F₁ s0 (monomial m 1) = mapSubfieldProd F₁ (s0 (monomial m 1)) := basisMonomials_constr_monomial _ m

lemma baseChangeLinearMapPoly_eq_sum (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) (p : MvPolynomial (Fin e) Ω) :
    baseChangeLinearMapPoly F₁ s0 p = ∑ v ∈ p.support, coeff v p • mapSubfieldProd F₁ (s0 (monomial v 1)) := by
  rw [linearMap_apply_eq_sum_monomial]; simp only [baseChangeLinearMapPoly_monomial]

lemma coeffBoundedProd_baseChangeLinearMapPoly (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) {r : ℝ} (hr : 0 ≤ r)
    {p : MvPolynomial (Fin e) Ω} (hp : CoeffBoundedPoly r p) : CoeffBoundedProd r (baseChangeLinearMapPoly F₁ s0 p) := by
  rw [baseChangeLinearMapPoly_eq_sum]
  refine CoeffBoundedProd.sum _ hr fun v _ => ?_
  simpa using (coeffBoundedProd_mapSubfieldProd hF (s0 (monomial v 1))).smul zero_le_one (hp v)

lemma baseChangeLinearMapPoly_mapSubfieldPoly (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) (p : MvPolynomial (Fin e) F₁) :
    baseChangeLinearMapPoly F₁ s0 (mapSubfieldPoly F₁ p) = mapSubfieldProd F₁ (s0 p) := by
  refine MvPolynomial.induction_on' p (fun u a => ?_) (fun p q hp hq => ?_)
  · have h1 : mapSubfieldPoly F₁ (monomial u a) = (a : Ω) • monomial u 1 := by
      simp [mapSubfieldPoly, map_monomial, smul_monomial]
    have h2 : monomial u a = a • monomial u (1 : F₁) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul, baseChangeLinearMapPoly_monomial, h2, map_smul, mapSubfieldProd_smul]
  · rw [mapSubfieldPoly_add, map_add, hp, hq, map_add, mapSubfieldProd_add]

lemma baseChangeLinearMapProd_eq_sum (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e) (x : PolyVecProd Ω e N) :
    baseChangeLinearMapProd F₁ s1 x = ∑ i, ∑ v ∈ (x.1 i).support, coeff v (x.1 i) • mapSubfieldMatrix F₁ (s1 (Pi.single i (monomial v 1), 0)) +
      ∑ j, x.2 j • mapSubfieldMatrix F₁ (s1 (0, Pi.single j 1)) := by
  rw [baseChangeLinearMapProd, LinearMap.coprod_apply]
  congr 1
  · rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, linearMap_apply_eq_sum_monomial]
    simp only [basisMonomials_constr_monomial]
  · rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (fun k => if j = k then (1 : Ω) else 0) = Pi.basisFun Ω (Fin N) j := by
      ext k; simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [this, Module.Basis.constr_basis]

lemma coeffBoundedMatrix_baseChangeLinearMapProd (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e) {r : ℝ} (hr : 0 ≤ r)
    {x : PolyVecProd Ω e N} (hx : CoeffBoundedProd r x) : CoeffBoundedMatrix r (baseChangeLinearMapProd F₁ s1 x) := by
  rw [baseChangeLinearMapProd_eq_sum]
  refine CoeffBoundedMatrix.add (CoeffBoundedMatrix.sum _ hr fun i _ => CoeffBoundedMatrix.sum _ hr fun v _ => ?_) (CoeffBoundedMatrix.sum _ hr fun j _ => ?_)
  · simpa using (coeffBoundedMatrix_mapSubfieldMatrix hF _).smul zero_le_one (hx.1 i v)
  · simpa using (coeffBoundedMatrix_mapSubfieldMatrix hF _).smul zero_le_one (hx.2 j)

lemma mapSubfieldProd_inl_monomial (i : Fin e) (m : Fin e →₀ ℕ) :
    mapSubfieldProd F₁ ((Pi.single i (monomial m 1), 0) : PolyVecProd F₁ e N) = (Pi.single i (monomial m 1), 0) := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · by_cases hk : k = i
    · subst hk; simp [mapSubfieldProd, mapSubfieldPoly, map_monomial]
    · simp [mapSubfieldProd, mapSubfieldPoly, Pi.single_apply, hk]
  · simp [mapSubfieldProd]

lemma mapSubfieldProd_inr_single (j : Fin N) :
    mapSubfieldProd F₁ ((0, Pi.single j 1) : PolyVecProd F₁ e N) = (0, Pi.single j 1) := by
  refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
  · simp [mapSubfieldProd, mapSubfieldPoly]
  · by_cases hl : l = j
    · subst hl; simp [mapSubfieldProd]
    · simp [mapSubfieldProd, Pi.single_apply, hl]

lemma baseChangeLinearMapProd_inl_monomial (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e) (i : Fin e) (m : Fin e →₀ ℕ) :
    baseChangeLinearMapProd F₁ s1 (Pi.single i (monomial m 1), 0) = mapSubfieldMatrix F₁ (s1 (Pi.single i (monomial m 1), 0)) := by
  rw [baseChangeLinearMapProd, LinearMap.coprod_apply, map_zero, add_zero, LinearMap.sum_apply]
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, basisMonomials_constr_monomial]
  · intro k _ hk
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hk, map_zero]
  · simp

lemma baseChangeLinearMapProd_inr_single (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e) (j : Fin N) :
    baseChangeLinearMapProd F₁ s1 (0, Pi.single j 1) = mapSubfieldMatrix F₁ (s1 (0, Pi.single j 1)) := by
  rw [baseChangeLinearMapProd, LinearMap.coprod_apply, LinearMap.sum_apply]
  dsimp only
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply, map_zero, Finset.sum_const_zero,
    zero_add]
  rw [← Pi.basisFun_apply Ω (Fin N) j, Module.Basis.constr_basis]

lemma koszulMap_baseChangeLinearMapProd_add_baseChange (F : Fin e → MvPolynomial (Fin e) F₁) (w : Fin N → MvPolynomial (Fin e) F₁)
    (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) (s1 : PolyVecProd F₁ e N →ₗ[F₁] PolyMatrix F₁ e)
    (hK : ∀ x, koszulMap F (s1 x) + s0 (linearCombinationMap F w x) = x) (x : PolyVecProd Ω e N) :
    koszulMap (fun i => mapSubfieldPoly F₁ (F i)) (baseChangeLinearMapProd F₁ s1 x) + baseChangeLinearMapPoly F₁ s0 (linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j)) x)
      = x := by
  have key : ∀ u : PolyVecProd F₁ e N, baseChangeLinearMapProd F₁ s1 (mapSubfieldProd F₁ u) = mapSubfieldMatrix F₁ (s1 u) →
      koszulMap (fun i => mapSubfieldPoly F₁ (F i)) (baseChangeLinearMapProd F₁ s1 (mapSubfieldProd F₁ u)) +
        baseChangeLinearMapPoly F₁ s0 (linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j)) (mapSubfieldProd F₁ u)) = mapSubfieldProd F₁ u := by
    intro u hu
    rw [hu, koszulMap_mapSubfield, linearCombinationMap_mapSubfield, baseChangeLinearMapPoly_mapSubfieldPoly, ← mapSubfieldProd_add, hK]
  let Φ1 : PolyVecProd Ω e N →ₗ[Ω] PolyVecProd Ω e N := (koszulMap (fun i => mapSubfieldPoly F₁ (F i))) ∘ₗ baseChangeLinearMapProd F₁ s1 +
    baseChangeLinearMapPoly F₁ s0 ∘ₗ linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j))
  have hΦ : Φ1 = LinearMap.id := by
    refine LinearMap.prod_ext (LinearMap.pi_ext' fun i => (basisMonomials (Fin e) Ω).ext fun m => ?_)
      (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    · have h := key (Pi.single i (monomial m 1), 0) (by rw [mapSubfieldProd_inl_monomial, baseChangeLinearMapProd_inl_monomial])
      rw [mapSubfieldProd_inl_monomial] at h
      simpa [Φ1, coe_basisMonomials] using h
    · have h := key (0, Pi.single j 1) (by rw [mapSubfieldProd_inr_single, baseChangeLinearMapProd_inr_single])
      rw [mapSubfieldProd_inr_single] at h
      simpa [Φ1] using h
  exact LinearMap.congr_fun hΦ x

lemma linearCombinationMap_baseChangeLinearMapPoly (F : Fin e → MvPolynomial (Fin e) F₁) (w : Fin N → MvPolynomial (Fin e) F₁)
    (s0 : MvPolynomial (Fin e) F₁ →ₗ[F₁] PolyVecProd F₁ e N) (hL : ∀ p, linearCombinationMap F w (s0 p) = p) (p : MvPolynomial (Fin e) Ω) :
    linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j)) (baseChangeLinearMapPoly F₁ s0 p) = p := by
  have h : linearCombinationMap (fun i => mapSubfieldPoly F₁ (F i)) (fun j => mapSubfieldPoly F₁ (w j)) ∘ₗ baseChangeLinearMapPoly F₁ s0 = LinearMap.id := by
    refine (basisMonomials (Fin e) Ω).ext fun m => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.id_apply, baseChangeLinearMapPoly_monomial, linearCombinationMap_mapSubfield, hL]
    simp [mapSubfieldPoly, map_monomial]
  exact LinearMap.congr_fun h p

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPolynomial IsUltrametricDist

section

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] {e N : ℕ}

lemma exists_coeffBoundedProd_max_pow_of_homotopy (Fo Gt : Fin e → MvPolynomial (Fin e) Ω) (wo : Fin N → MvPolynomial (Fin e) Ω)
    (S0 : MvPolynomial (Fin e) Ω →ₗ[Ω] PolyVecProd Ω e N) (S1 : PolyVecProd Ω e N →ₗ[Ω] PolyMatrix Ω e)
    (hK1 : ∀ x, koszulMap Fo (S1 x) + S0 (linearCombinationMap Fo wo x) = x)
    (hB0 : ∀ r p, 0 ≤ r → CoeffBoundedPoly r p → CoeffBoundedProd r (S0 p)) (hB1 : ∀ r x, 0 ≤ r → CoeffBoundedProd r x → CoeffBoundedMatrix r (S1 x))
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hE : ∀ i, CoeffBoundedPoly ε (Gt i - Fo i))
    (x : PolyVecProd Ω e N) {B : ℝ} (hB : 0 ≤ B) (hx : CoeffBoundedProd B x) (hr : CoeffBoundedPoly δ (linearCombinationMap Gt wo x)) (n : ℕ) :
    ∃ x' : PolyVecProd Ω e N, x'.2 = x.2 ∧ linearCombinationMap Gt wo x' = linearCombinationMap Gt wo x ∧ CoeffBoundedProd (max δ (ε ^ n * B)) x' := by
  induction n with
  | zero => exact ⟨x, rfl, rfl, hx.mono (by simp)⟩
  | succ n ih =>
    obtain ⟨x', h2, hL, hb⟩ := ih
    have hc : 0 ≤ max δ (ε ^ n * B) := le_max_of_le_left hδ0
    have ha : CoeffBoundedMatrix (max δ (ε ^ n * B)) (S1 x') := hB1 _ x' hc hb
    refine ⟨x' - koszulMap Gt (S1 x'), ?_, ?_, ?_⟩
    · simp [koszulMap_apply, h2]
    · rw [map_sub, linearCombinationMap_koszulMap, sub_zero, hL]
    · have hx' : x' - koszulMap Gt (S1 x') = S0 (linearCombinationMap Fo wo x') - koszulMap (Gt - Fo) (S1 x') := by
        rw [← koszulMap_sub_koszulMap]
        calc x' - koszulMap Gt (S1 x') = (koszulMap Fo (S1 x') + S0 (linearCombinationMap Fo wo x')) - koszulMap Gt (S1 x') := by rw [hK1 x']
          _ = _ := by abel
      have hLF : linearCombinationMap Fo wo x' = linearCombinationMap Gt wo x' - ∑ i, x'.1 i * (Gt i - Fo i) := by rw [← linearCombinationMap_sub_linearCombinationMap]; abel
      have hc' : 0 ≤ max δ (ε * max δ (ε ^ n * B)) := le_max_of_le_left hδ0
      have h1 : CoeffBoundedPoly (max δ (ε * max δ (ε ^ n * B))) (linearCombinationMap Fo wo x') := by
        rw [hLF, hL]
        exact (hr.mono (le_max_left _ _)).sub
          ((coeffBoundedPoly_sum_mul hc hε0 hE hb).mono (by rw [mul_comm]; exact le_max_right _ _))
      have hE' : ∀ j, CoeffBoundedPoly ε ((Gt - Fo) j) := fun j => by simpa using hE j
      have h2' : CoeffBoundedProd (max δ (ε * max δ (ε ^ n * B))) (koszulMap (N := N) (Gt - Fo) (S1 x')) :=
        (coeffBoundedProd_koszulMap hc hε0 hE' ha).mono (by rw [mul_comm]; exact le_max_right _ _)
      rw [hx']
      refine ((hB0 _ _ hc' h1).sub h2').mono ?_
      apply max_le (le_max_left _ _)
      calc ε * max δ (ε ^ n * B) = max (ε * δ) (ε * (ε ^ n * B)) := mul_max_of_nonneg _ _ hε0
        _ ≤ max δ (ε ^ (n + 1) * B) := max_le_max (by nlinarith) (le_of_eq (by ring))

lemma false_of_norm_snd_eq_one_of_homotopy (Fo Gt : Fin e → MvPolynomial (Fin e) Ω) (wo : Fin N → MvPolynomial (Fin e) Ω)
    (S0 : MvPolynomial (Fin e) Ω →ₗ[Ω] PolyVecProd Ω e N) (S1 : PolyVecProd Ω e N →ₗ[Ω] PolyMatrix Ω e)
    (hK1 : ∀ x, koszulMap Fo (S1 x) + S0 (linearCombinationMap Fo wo x) = x)
    (hB0 : ∀ r p, 0 ≤ r → CoeffBoundedPoly r p → CoeffBoundedProd r (S0 p)) (hB1 : ∀ r x, 0 ≤ r → CoeffBoundedProd r x → CoeffBoundedMatrix r (S1 x))
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hE : ∀ i, CoeffBoundedPoly ε (Gt i - Fo i))
    (x : PolyVecProd Ω e N) {B : ℝ} (hB : 0 ≤ B) (hx : CoeffBoundedProd B x) (hr : CoeffBoundedPoly δ (linearCombinationMap Gt wo x))
    (j0 : Fin N) (hj0 : ‖x.2 j0‖ = 1) : False := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (B + 1) by positivity) hε1
  obtain ⟨x', h2, -, hb⟩ :=
    exists_coeffBoundedProd_max_pow_of_homotopy Fo Gt wo S0 S1 hK1 hB0 hB1 hε0 hε1.le hδ0 hE x hB hx hr n
  have hj := hb.2 j0
  rw [h2, hj0] at hj
  have hlt : ε ^ n * B < 1 := by
    calc ε ^ n * B ≤ 1 / (B + 1) * B := mul_le_mul_of_nonneg_right hn.le hB
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  exact absurd hj (not_le.mpr (max_lt hδ1 hlt))

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPolynomial IsUltrametricDist

section

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] {e N : ℕ}

def CoeffTendsToZero {e : ℕ} (f : MvPowerSeries (Fin e) Ω) : Prop :=
  Tendsto (fun m => ‖MvPowerSeries.coeff m f‖) cofinite (𝓝 0)

lemma coeffTendsToZero_iff_mvPowerSeries_isRestricted (f : MvPowerSeries (Fin e) Ω) : CoeffTendsToZero f ↔ MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) f := by
  simp [CoeffTendsToZero, MvPowerSeries.IsRestricted, Finsupp.prod]

lemma CoeffTendsToZero.add {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) : CoeffTendsToZero (f + g) := by
  rw [coeffTendsToZero_iff_mvPowerSeries_isRestricted] at *; exact MvPowerSeries.isRestricted.add _ hf hg
lemma CoeffTendsToZero.neg {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) : CoeffTendsToZero (-f) := by
  rw [coeffTendsToZero_iff_mvPowerSeries_isRestricted] at *; exact MvPowerSeries.isRestricted.neg _ hf
lemma CoeffTendsToZero.sub {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) : CoeffTendsToZero (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma CoeffTendsToZero.mul {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) : CoeffTendsToZero (f * g) := by
  rw [coeffTendsToZero_iff_mvPowerSeries_isRestricted] at *; exact MvPowerSeries.isRestricted.mul _ hf hg
lemma CoeffTendsToZero.smul (c : Ω) {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) : CoeffTendsToZero (c • f) := by
  have := hf.const_mul ‖c‖
  simpa [CoeffTendsToZero, map_smul, norm_mul] using this
lemma CoeffTendsToZero.coe (p : MvPolynomial (Fin e) Ω) : CoeffTendsToZero (p : MvPowerSeries (Fin e) Ω) := by
  refine tendsto_const_nhds.congr' ?_
  refine eventually_cofinite.mpr ((p.support.finite_toSet).subset fun m hm => ?_)
  simp only [Set.mem_setOf_eq, MvPolynomial.coeff_coe] at hm
  simp only [Finset.mem_coe, mem_support_iff]
  intro h0; exact hm (by simp [h0])
lemma CoeffTendsToZero.sum {ι : Type*} (t : Finset ι) {f : ι → MvPowerSeries (Fin e) Ω} (h : ∀ k ∈ t, CoeffTendsToZero (f k)) :
    CoeffTendsToZero (∑ k ∈ t, f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [CoeffTendsToZero] using (tendsto_const_nhds : Tendsto (fun _ : Fin e →₀ ℕ => (0 : ℝ)) cofinite (𝓝 0))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma exists_pos_coeffBoundedSeries_of_coeffTendsToZero {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) : ∃ b, 0 < b ∧ CoeffBoundedSeries b f := by
  classical
  have hev : ∀ᶠ m in cofinite, ‖MvPowerSeries.coeff m f‖ < 1 := hf.eventually (eventually_lt_nhds one_pos)
  have hS := eventually_cofinite.mp hev
  refine ⟨1 + ∑ m ∈ hS.toFinset, ‖MvPowerSeries.coeff m f‖, by positivity, fun m => ?_⟩
  by_cases hm : m ∈ hS.toFinset
  · have := Finset.single_le_sum (f := fun m => ‖MvPowerSeries.coeff m f‖) (fun _ _ => norm_nonneg _) hm
    linarith
  · have : ‖MvPowerSeries.coeff m f‖ < 1 := by simpa using hm
    have : 0 ≤ ∑ m ∈ hS.toFinset, ‖MvPowerSeries.coeff m f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith

lemma exists_mvPolynomial_coeffBoundedSeries_sub {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin e) Ω, CoeffBoundedSeries δ (f - (p : MvPowerSeries (Fin e) Ω)) ∧ ∀ m, ‖coeff m p‖ ≤ ‖MvPowerSeries.coeff m f‖ := by
  classical
  have hev : ∀ᶠ m in cofinite, ‖MvPowerSeries.coeff m f‖ < δ := hf.eventually (eventually_lt_nhds hδ)
  have hS := eventually_cofinite.mp hev
  refine ⟨∑ m ∈ hS.toFinset, monomial m (MvPowerSeries.coeff m f), ?_, ?_⟩
  · intro m
    rw [map_sub, MvPolynomial.coeff_coe, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_cases hm : ‖MvPowerSeries.coeff m f‖ < δ
    · simp [hm, hm.le]
    · simp [hm, hδ.le]
  · intro m
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    split_ifs <;> simp

lemma exists_lt_one_coeffBoundedSeries_of_norm_coeff_lt_one {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (h1 : ∀ m, ‖MvPowerSeries.coeff m f‖ < 1) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ CoeffBoundedSeries ε f := by
  classical
  have hev : ∀ᶠ m in cofinite, ‖MvPowerSeries.coeff m f‖ < 1 / 2 :=
    hf.eventually (eventually_lt_nhds (by norm_num))
  have hS := eventually_cofinite.mp hev
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨m0, hm0, hmax⟩ := hS.toFinset.exists_max_image (fun m => ‖MvPowerSeries.coeff m f‖) hne
    refine ⟨max (1 / 2) ‖MvPowerSeries.coeff m0 f‖, by positivity, max_lt (by norm_num) (h1 m0), fun m => ?_⟩
    by_cases hm : m ∈ hS.toFinset
    · exact (hmax m hm).trans (le_max_right _ _)
    · have : ‖MvPowerSeries.coeff m f‖ < 1 / 2 := by simpa using hm
      exact this.le.trans (le_max_left _ _)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun m => ?_⟩
    have hm : m ∉ hS.toFinset := fun hm => hne ⟨m, hm⟩
    have : ‖MvPowerSeries.coeff m f‖ < 1 / 2 := by simpa using hm
    exact this.le

variable [CompleteSpace Ω]

lemma summable_of_norm_le_geometric {f : ℕ → Ω} {ε b : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h : ∀ n, ‖f n‖ ≤ ε ^ n * b) :
    Summable f := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm h (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).mul_const b)

lemma hasSum_sub_succ_of_tendsto_zero {d : ℕ → Ω} (hd : Tendsto d atTop (𝓝 0)) (hs : Summable fun n => d n - d (n + 1)) :
    HasSum (fun n => d n - d (n + 1)) (d 0) := by
  have h1 := hs.hasSum
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (d i - d (i + 1))) atTop (𝓝 (d 0)) := by
    simp_rw [Finset.sum_range_sub']; simpa using (tendsto_const_nhds (x := d 0)).sub hd
  rw [← tendsto_nhds_unique h1.tendsto_sum_nat h2]; exact h1

lemma mvPolynomial_coe_smul (c : Ω) (p : MvPolynomial (Fin e) Ω) :
    ((c • p : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) = c • (p : MvPowerSeries (Fin e) Ω) := by
  ext m; simp [MvPolynomial.coeff_coe, AddMonoidAlgebra.coeff_smul_apply]

lemma mvPolynomial_coe_sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin e) Ω) :
    ((∑ k ∈ t, f k : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) = ∑ k ∈ t, (f k : MvPowerSeries (Fin e) Ω) :=
  map_sum (MvPolynomial.coeToMvPowerSeries.ringHom) f t

lemma exists_eq_sum_mul_add_sum_smul_of_coeffTendsToZero (Fo : Fin e → MvPolynomial (Fin e) Ω) (wo : Fin N → MvPolynomial (Fin e) Ω)
    (S0 : MvPolynomial (Fin e) Ω →ₗ[Ω] PolyVecProd Ω e N) (hL0 : ∀ p, linearCombinationMap Fo wo (S0 p) = p)
    (hB0 : ∀ r p, 0 ≤ r → CoeffBoundedPoly r p → CoeffBoundedProd r (S0 p))
    (G : Fin e → MvPowerSeries (Fin e) Ω) (hGr : ∀ i, CoeffTendsToZero (G i)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE : ∀ i, CoeffBoundedSeries ε (G i - (Fo i : MvPowerSeries (Fin e) Ω)))
    (h : MvPowerSeries (Fin e) Ω) (hh : CoeffTendsToZero h) :
    ∃ (q : Fin e → MvPowerSeries (Fin e) Ω) (μ : Fin N → Ω), (∀ i, CoeffTendsToZero (q i)) ∧
      h = ∑ i, q i * G i + ∑ j, μ j • (wo j : MvPowerSeries (Fin e) Ω) := by
  classical
  set Lr : PolyVecProd Ω e N → MvPowerSeries (Fin e) Ω := fun x =>
    ∑ i, (x.1 i : MvPowerSeries (Fin e) Ω) * G i + ∑ j, x.2 j • (wo j : MvPowerSeries (Fin e) Ω) with hLr_def
  have hLr : ∀ x, Lr x = ((linearCombinationMap Fo wo x : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) +
      ∑ i, (x.1 i : MvPowerSeries (Fin e) Ω) * (G i - Fo i) := by
    intro x
    simp only [hLr_def, linearCombinationMap_apply, MvPolynomial.coe_add, mvPolynomial_coe_sum, MvPolynomial.coe_mul, mvPolynomial_coe_smul, mul_sub,
      Finset.sum_sub_distrib]
    abel
  have hRsLr : ∀ x, CoeffTendsToZero (Lr x) := fun x =>
    (CoeffTendsToZero.sum _ fun i _ => (CoeffTendsToZero.coe _).mul (hGr i)).add (CoeffTendsToZero.sum _ fun j _ => (CoeffTendsToZero.coe _).smul _)
  obtain ⟨b, hb0, hb⟩ := exists_pos_coeffBoundedSeries_of_coeffTendsToZero hh
  have step : ∀ n : ℕ, ∀ r, CoeffTendsToZero r → CoeffBoundedSeries (ε ^ n * b) r → ∃ x : PolyVecProd Ω e N,
      CoeffBoundedProd (ε ^ n * b) x ∧ CoeffBoundedSeries (ε ^ (n + 1) * b) (r - Lr x) ∧ CoeffTendsToZero (r - Lr x) := by
    intro n r hr hrb
    have hc : 0 < ε ^ n * b := by positivity
    obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_coeffBoundedSeries_sub hr (mul_pos hε0 hc)
    have hpB : CoeffBoundedPoly (ε ^ n * b) p := fun m => (hp2 m).trans (hrb m)
    have hx := hB0 _ p hc.le hpB
    refine ⟨S0 p, hx, ?_, hr.sub (hRsLr _)⟩
    rw [hLr, hL0]
    have e1 : r - ((p : MvPowerSeries (Fin e) Ω) + ∑ i, ((S0 p).1 i : MvPowerSeries (Fin e) Ω) * (G i - Fo i)) =
        (r - p) - ∑ i, ((S0 p).1 i : MvPowerSeries (Fin e) Ω) * (G i - Fo i) := by abel
    rw [e1]
    refine (hp1.mono (le_of_eq (by ring))).sub (CoeffBoundedSeries.sum _ (by positivity) fun i _ => ?_)
    exact ((coeffBoundedPoly_iff_coeffBoundedSeries.mp (hx.1 i)).mul hc.le hε0.le (hE i)).mono (le_of_eq (by ring))
  choose! X hX using step
  let rs : ℕ → MvPowerSeries (Fin e) Ω := fun n => Nat.rec h (fun k r => r - Lr (X k r)) n
  have hrs_succ : ∀ n, rs (n + 1) = rs n - Lr (X n (rs n)) := fun n => rfl
  have hrs : ∀ n, CoeffTendsToZero (rs n) ∧ CoeffBoundedSeries (ε ^ n * b) (rs n) := by
    intro n; induction n with
    | zero => refine ⟨hh, ?_⟩; show CoeffBoundedSeries (ε ^ 0 * b) h; simpa using hb
    | succ n ih => rw [hrs_succ]; exact ⟨(hX n _ ih.1 ih.2).2.2, (hX n _ ih.1 ih.2).2.1⟩
  set xs : ℕ → PolyVecProd Ω e N := fun n => X n (rs n) with hxs_def
  have hxs : ∀ n, CoeffBoundedProd (ε ^ n * b) (xs n) := fun n => (hX n _ (hrs n).1 (hrs n).2).1
  have hsumq : ∀ i m, Summable (fun n => coeff m ((xs n).1 i)) := fun i m =>
    summable_of_norm_le_geometric hε0.le hε1 (fun n => (hxs n).1 i m)
  have hsumμ : ∀ j, Summable (fun n => (xs n).2 j) := fun j =>
    summable_of_norm_le_geometric hε0.le hε1 (fun n => (hxs n).2 j)
  obtain ⟨q, hq⟩ : ∃ q : Fin e → MvPowerSeries (Fin e) Ω,
      ∀ i m, MvPowerSeries.coeff m (q i) = ∑' n, coeff m ((xs n).1 i) :=
    ⟨fun i m => ∑' n, coeff m ((xs n).1 i), fun i m => rfl⟩
  refine ⟨q, fun j => ∑' n, (xs n).2 j, fun i => ?_, ?_⟩
  · rw [CoeffTendsToZero, NormedAddGroup.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show 0 < δ / b by positivity) hε1
    refine eventually_cofinite.mpr
      (((Finset.range n0).biUnion fun n => ((xs n).1 i).support).finite_toSet.subset fun m hm => ?_)
    by_contra hmT
    apply hm
    simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Finset.mem_coe, mem_support_iff,
      not_exists, not_and, Set.mem_Iio, ne_eq, not_not] at hmT
    rw [norm_norm, hq]
    have hb' : ε ^ n0 * b < δ := by rwa [lt_div_iff₀ hb0] at hn0
    refine lt_of_le_of_lt (norm_tsum_le_of_forall_le fun n => ?_) hb'
    by_cases hn : n < n0
    · rw [hmT n hn, norm_zero]; positivity
    · exact ((hxs n).1 i m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hε0.le hε1.le (not_lt.mp hn)) hb0.le)
  · ext m
    have key : HasSum (fun n => MvPowerSeries.coeff m (Lr (xs n))) (MvPowerSeries.coeff m h) := by
      have e1 : ∀ n, MvPowerSeries.coeff m (Lr (xs n)) =
          MvPowerSeries.coeff m (rs n) - MvPowerSeries.coeff m (rs (n + 1)) := by
        intro n; rw [hrs_succ, map_sub]; ring
      simp_rw [e1]
      refine hasSum_sub_succ_of_tendsto_zero (d := fun n => MvPowerSeries.coeff m (rs n)) ?_ ?_
      · exact squeeze_zero_norm (fun n => (hrs n).2 m)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0.le hε1).mul_const b)
      · refine summable_of_norm_le_geometric hε0.le hε1 (b := b) fun n => ?_
        rw [sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le ((hrs n).2 m) ?_)
        rw [norm_neg]
        exact ((hrs (n + 1)).2 m).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0.le hε1.le (Nat.le_succ n)) hb0.le)
    have key2 : HasSum (fun n => MvPowerSeries.coeff m (Lr (xs n)))
        (MvPowerSeries.coeff m (∑ i, q i * G i + ∑ j, (∑' n, (xs n).2 j) • (wo j : MvPowerSeries (Fin e) Ω))) := by
      simp only [hLr_def, map_add, map_sum, MvPowerSeries.coeff_mul, map_smul, smul_eq_mul, MvPolynomial.coeff_coe]
      refine HasSum.add (hasSum_sum fun i _ => hasSum_sum fun p _ => ?_) (hasSum_sum fun j _ => ?_)
      · rw [hq]; exact (hsumq i p.1).hasSum.mul_right _
      · exact (hsumμ j).hasSum.mul_right _
    exact key.unique key2

end

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

noncomputable section

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology IsUltrametricDist

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

lemma mvPolynomial_coe_sub {e : ℕ} (p q : MvPolynomial (Fin e) Ω) :
    ((p - q : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) = p - q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p q

lemma mvPolynomial_coe_one {e : ℕ} : ((1 : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) = 1 :=
  map_one MvPolynomial.coeToMvPowerSeries.ringHom

set_option synthInstance.maxHeartbeats 80000 in
theorem exists_finite_complement_and_ne_top_of_reducesToPolynomial (F₁ : Subfield Ω) (hF : ∀ x ∈ F₁, ‖x‖ ≤ 1) {e : ℕ}
    (Φ : Fin e → MvPowerSeries (Fin e) Ω) (P : Fin e → MvPolynomial (Fin e) F₁) (y : Fin e → Ω) (ybar : Fin e → F₁)
    (hΦ : ∀ i, IsIntegralRestricted (Φ i)) (hred : ∀ i, ReducesToPolynomial F₁ (Φ i) (P i)) (hy : ∀ i, ‖y i - (ybar i : Ω)‖ < 1)
    (hfin : Module.Finite F₁ (MvPolynomial (Fin e) F₁ ⧸ fiberIdeal P ybar)) (hone : (1 : MvPolynomial (Fin e) F₁) ∉ fiberIdeal P ybar)
    (hkos : ∀ q : Fin e → MvPolynomial (Fin e) F₁, ∑ i, q i * (P i - MvPolynomial.C (ybar i)) = 0 →
      ∃ a : Fin e → Fin e → MvPolynomial (Fin e) F₁, ∀ i, q i = ∑ j, (a i j - a j i) * (P j - MvPolynomial.C (ybar j))) :
    (∃ (N : ℕ) (w : Fin N → MvPowerSeries (Fin e) Ω), (∀ j, CoeffTendsToZero (w j)) ∧
      ∀ h : MvPowerSeries (Fin e) Ω, CoeffTendsToZero h → ∃ (q : Fin e → MvPowerSeries (Fin e) Ω) (μ : Fin N → Ω),
        (∀ i, CoeffTendsToZero (q i)) ∧ h = ∑ i, q i * (Φ i - MvPowerSeries.C (y i)) + ∑ j, μ j • w j) ∧
    (¬ ∃ q : Fin e → MvPowerSeries (Fin e) Ω, (∀ i, CoeffTendsToZero (q i)) ∧
      ∑ i, q i * (Φ i - MvPowerSeries.C (y i)) = 1) := by
  classical
  have hF1 : ∀ c : F₁, c ≠ 0 → ‖(c : Ω)‖ = 1 := by
    intro c hc
    have h1 := hF c c.2
    have h2 := hF ((c⁻¹ : F₁) : Ω) (c⁻¹).2
    have hc' : (c : Ω) ≠ 0 := by exact_mod_cast hc
    rw [Subfield.coe_inv, norm_inv] at h2
    have hpos : 0 < ‖(c : Ω)‖ := norm_pos_iff.mpr hc'
    exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
  have hybar : ∀ i, ‖((ybar i : F₁) : Ω)‖ ≤ 1 := fun i => hF _ (ybar i).2
  have hy1 : ∀ i, ‖y i‖ ≤ 1 := fun i => by
    have : y i = (y i - ybar i) + ybar i := by ring
    rw [this]; exact (norm_add_le_max _ _).trans (max_le (hy i).le (hybar i))
  set F : Fin e → MvPolynomial (Fin e) F₁ := fun i => P i - MvPolynomial.C (ybar i) with hFdef
  obtain ⟨N, w, s0, s1, hL, hK⟩ := exists_contracting_homotopy F hfin hkos
  set Fo : Fin e → MvPolynomial (Fin e) Ω := fun i => mapSubfieldPoly F₁ (F i) with hFo
  set wo : Fin N → MvPolynomial (Fin e) Ω := fun j => mapSubfieldPoly F₁ (w j) with hwo
  have hL0 : ∀ p, linearCombinationMap Fo wo (baseChangeLinearMapPoly F₁ s0 p) = p := linearCombinationMap_baseChangeLinearMapPoly F w s0 hL
  have hK1 : ∀ x, koszulMap Fo (baseChangeLinearMapProd F₁ s1 x) + baseChangeLinearMapPoly F₁ s0 (linearCombinationMap Fo wo x) = x := koszulMap_baseChangeLinearMapProd_add_baseChange F w s0 s1 hK
  have hB0 : ∀ r p, 0 ≤ r → CoeffBoundedPoly r p → CoeffBoundedProd r (baseChangeLinearMapPoly F₁ s0 p) := fun r p hr hp => coeffBoundedProd_baseChangeLinearMapPoly hF s0 hr hp
  have hB1 : ∀ r x, 0 ≤ r → CoeffBoundedProd r x → CoeffBoundedMatrix r (baseChangeLinearMapProd F₁ s1 x) := fun r x hr hx => coeffBoundedMatrix_baseChangeLinearMapProd hF s1 hr hx
  set G : Fin e → MvPowerSeries (Fin e) Ω := fun i => Φ i - MvPowerSeries.C (y i) with hGdef
  have hGFo : ∀ i m, ‖MvPowerSeries.coeff m (G i - (Fo i : MvPowerSeries (Fin e) Ω))‖ < 1 := by
    intro i m
    have key : MvPowerSeries.coeff m (G i - (Fo i : MvPowerSeries (Fin e) Ω)) =
        (MvPowerSeries.coeff m (Φ i) - ((MvPolynomial.coeff m (P i) : F₁) : Ω)) -
          (if m = 0 then y i - ybar i else 0) := by
      simp only [hGdef, hFo, hFdef, mapSubfieldPoly, map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
        MvPolynomial.coeff_sub, MvPowerSeries.coeff_C, MvPolynomial.coeff_C, MvPolynomial.map_C,
        Subfield.coe_subtype]
      by_cases hm : m = 0
      · subst hm; simp only [eq_self_iff_true, if_true, ↓reduceIte]; ring
      · simp [hm, Ne.symm hm]
    rw [key]
    by_cases hm : m = 0
    · simp only [hm, eq_self_iff_true, if_true, ↓reduceIte]
      rw [sub_eq_add_neg]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (hred i 0) (by rw [norm_neg]; exact hy i))
    · simp only [hm, if_false, ↓reduceIte, sub_zero]
      exact hred i m
  have hRsG : ∀ i, CoeffTendsToZero (G i) := fun i => by
    have : MvPowerSeries.C (y i) = ((MvPolynomial.C (y i) : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω) :=
      (MvPolynomial.coe_C _).symm
    simp only [hGdef]; rw [this]; exact CoeffTendsToZero.sub (hΦ i).2 (CoeffTendsToZero.coe _)
  have hRsE : ∀ i, CoeffTendsToZero (G i - (Fo i : MvPowerSeries (Fin e) Ω)) := fun i => (hRsG i).sub (CoeffTendsToZero.coe _)
  obtain ⟨ε, hε0, hε1, hE⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ i, CoeffBoundedSeries ε (G i - (Fo i : MvPowerSeries (Fin e) Ω)) := by
    choose εs hεs0 hεs1 hεsB using fun i => exists_lt_one_coeffBoundedSeries_of_norm_coeff_lt_one (hRsE i) (hGFo i)
    let T : Finset ℝ := insert (1 / 2) (Finset.univ.image εs)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    refine ⟨T.max' hT, lt_of_lt_of_le (by norm_num) (T.le_max' _ (Finset.mem_insert_self _ _)), ?_,
      fun i => (hεsB i).mono (T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
    rcases Finset.mem_insert.mp (T.max'_mem hT) with h | h
    · rw [h]; norm_num
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      rw [← hi]; exact hεs1 i
  have hG1 : ∀ i, CoeffBoundedSeries 1 (G i) := fun i m => by
    simp only [hGdef, map_sub, MvPowerSeries.coeff_C]
    rw [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le ((hΦ i).1 m) ?_)
    rw [norm_neg]; split_ifs
    · exact hy1 i
    · simp
  refine ⟨⟨N, fun j => (wo j : MvPowerSeries (Fin e) Ω), fun j => CoeffTendsToZero.coe _, fun h hh => ?_⟩, ?_⟩
  · exact exists_eq_sum_mul_add_sum_smul_of_coeffTendsToZero Fo wo (baseChangeLinearMapPoly F₁ s0) hL0 hB0 G hRsG hε0 hε1 hE h hh
  rintro ⟨q, hq, hsum⟩
  have hu : ∃ j0, (s0 1).2 j0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hone
    have h1 := hL 1
    rw [linearCombinationMap_apply, show (s0 1).2 = 0 from funext hcon] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h1
    rw [← h1]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨j0, hj0⟩ := hu
  obtain ⟨B, hB1', hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, CoeffBoundedSeries B (q i) := by
    choose bs hbs0 hbsB using fun i => exists_pos_coeffBoundedSeries_of_coeffTendsToZero (hq i)
    have hnn : 0 ≤ ∑ i, bs i := Finset.sum_nonneg fun i _ => (hbs0 i).le
    refine ⟨1 + ∑ i, bs i, by linarith, fun i => (hbsB i).mono ?_⟩
    have := Finset.single_le_sum (f := bs) (fun i _ => (hbs0 i).le) (Finset.mem_univ i)
    linarith
  have hB0' : (0 : ℝ) ≤ B := by linarith
  choose qt hqt1 hqt2 using fun i => exists_mvPolynomial_coeffBoundedSeries_sub (hq i) (show (0 : ℝ) < 1 / 2 by norm_num)
  set δ2 : ℝ := 1 / (2 * (B + 1)) with hδ2
  have hδ2pos : 0 < δ2 := by positivity
  choose Gt hGt1 hGt2 using fun i => exists_mvPolynomial_coeffBoundedSeries_sub (hRsG i) hδ2pos
  set x : PolyVecProd Ω e N := ((fun i => qt i, 0) : PolyVecProd Ω e N) - mapSubfieldProd F₁ (s0 1) with hxdef
  have hx : CoeffBoundedProd B x := by
    refine CoeffBoundedProd.sub ⟨fun i m => (hqt2 i m).trans (hB i m), fun j => by simpa using hB0'⟩
      ((coeffBoundedProd_mapSubfieldProd hF _).mono hB1')
  have hx2 : ‖x.2 j0‖ = 1 := by
    simp only [hxdef, mapSubfieldProd, Prod.snd_sub, Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg]
    exact hF1 _ hj0
  have hε'1 : max ε δ2 < 1 := max_lt hε1 (by rw [hδ2, div_lt_one (by positivity)]; linarith)
  have hE' : ∀ i, CoeffBoundedPoly (max ε δ2) (Gt i - Fo i) := fun i => by
    rw [coeffBoundedPoly_iff_coeffBoundedSeries, mvPolynomial_coe_sub]
    have : (Gt i : MvPowerSeries (Fin e) Ω) - Fo i = (G i - Fo i) - (G i - Gt i) := by abel
    rw [this]; exact ((hE i).mono (le_max_left _ _)).sub ((hGt1 i).mono (le_max_right _ _))
  have hGt1' : ∀ i, CoeffBoundedSeries 1 (Gt i : MvPowerSeries (Fin e) Ω) := fun i =>
    coeffBoundedPoly_iff_coeffBoundedSeries.mp fun m => (hGt2 i m).trans (hG1 i m)
  have hr : CoeffBoundedPoly (max (1 / 2) (max (B * δ2) (max ε δ2))) (linearCombinationMap Gt wo x) := by
    have e2 : linearCombinationMap Gt wo (mapSubfieldProd F₁ (s0 1)) = 1 + ∑ i, (mapSubfieldProd F₁ (s0 1)).1 i * (Gt i - Fo i) := by
      have h1 := linearCombinationMap_sub_linearCombinationMap Fo Gt wo (mapSubfieldProd F₁ (s0 1))
      have h2 : linearCombinationMap Fo wo (mapSubfieldProd F₁ (s0 1)) = 1 := by
        rw [hFo, hwo, linearCombinationMap_mapSubfield, hL]; simp [mapSubfieldPoly]
      rw [← h1, h2]; abel
    have e1 : linearCombinationMap Gt wo x = (∑ i, qt i * Gt i - 1) - ∑ i, (mapSubfieldProd F₁ (s0 1)).1 i * (Gt i - Fo i) := by
      rw [hxdef, map_sub, e2, linearCombinationMap_apply]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]; abel
    rw [e1, coeffBoundedPoly_iff_coeffBoundedSeries, mvPolynomial_coe_sub, mvPolynomial_coe_sub, mvPolynomial_coe_sum, mvPolynomial_coe_one, ← hsum]
    have e3 : (∑ i, ((qt i * Gt i : MvPolynomial (Fin e) Ω) : MvPowerSeries (Fin e) Ω)) - ∑ i, q i * G i =
        ∑ i, -((q i - qt i) * Gt i) + ∑ i, q i * ((Gt i : MvPowerSeries (Fin e) Ω) - G i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.coe_mul]; ring
    rw [e3]
    refine CoeffBoundedSeries.sub (CoeffBoundedSeries.add (CoeffBoundedSeries.sum _ (by positivity) fun i _ => ?_) (CoeffBoundedSeries.sum _ (by positivity) fun i _ => ?_)) ?_
    · exact (((hqt1 i).mul (by norm_num) zero_le_one (hGt1' i)).neg).mono (by simp)
    · have : CoeffBoundedSeries δ2 ((Gt i : MvPowerSeries (Fin e) Ω) - G i) := by
        have h' := (hGt1 i).neg; rwa [neg_sub] at h'
      exact ((hB i).mul hB0' hδ2pos.le this).mono (le_max_of_le_right (le_max_left _ _))
    · rw [← coeffBoundedPoly_iff_coeffBoundedSeries]
      exact (coeffBoundedPoly_sum_mul zero_le_one (by positivity) hE' (coeffBoundedProd_mapSubfieldProd hF _)).mono
        (by rw [one_mul]; exact le_max_of_le_right (le_max_right _ _))
  have hδ1 : max (1 / 2) (max (B * δ2) (max ε δ2)) < 1 := by
    refine max_lt (by norm_num) (max_lt ?_ hε'1)
    rw [hδ2, mul_one_div, div_lt_one (by positivity)]; linarith
  exact false_of_norm_snd_eq_one_of_homotopy Fo Gt wo (baseChangeLinearMapPoly F₁ s0) (baseChangeLinearMapProd F₁ s1) hK1 hB0 hB1 (by positivity) hε'1 (by positivity) hδ1
    hE' x hB0' hx hr j0 hx2

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

end

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

open Filter Topology MvPowerSeries

variable {Ω : Type*} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]

theorem norm_tsum_le_of_forall_norm_le {ι : Type*} {f : ι → Ω} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑' i, f i‖ ≤ C := by
  by_cases hs : Summable f
  · have h2 := hs.hasSum
    unfold HasSum at h2
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp h2) ?_
    intro s
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)
  · simp [tsum_eq_zero_of_not_summable hs, hC]

theorem coeffTendsToZero_iff_isRestricted {e : ℕ} (f : MvPowerSeries (Fin e) Ω) : CoeffTendsToZero f ↔ IsRestricted (fun _ => (1 : ℝ)) f := by
  simp [CoeffTendsToZero, IsRestricted, Finsupp.prod]

variable {e : ℕ}

theorem coeffTendsToZero_of_finite_support {f : MvPowerSeries (Fin e) Ω} (h : {m | MvPowerSeries.coeff m f ≠ 0}.Finite) : CoeffTendsToZero f := by
  unfold CoeffTendsToZero
  apply tendsto_nhds_of_eventually_eq
  rw [Filter.eventually_cofinite]
  refine h.subset ?_
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm ⊢
  intro h0; exact hm (by simp [h0])

variable (Ω e) in
def tateAlgebra : Subalgebra Ω (MvPowerSeries (Fin e) Ω) where
  carrier := {f | CoeffTendsToZero f}
  mul_mem' {a b} ha hb := (coeffTendsToZero_iff_isRestricted _).2 (isRestricted.mul _ ((coeffTendsToZero_iff_isRestricted _).1 ha) ((coeffTendsToZero_iff_isRestricted _).1 hb))
  one_mem' := (coeffTendsToZero_iff_isRestricted _).2 (isRestricted_one _)
  add_mem' {a b} ha hb := (coeffTendsToZero_iff_isRestricted _).2 (isRestricted.add _ ((coeffTendsToZero_iff_isRestricted _).1 ha) ((coeffTendsToZero_iff_isRestricted _).1 hb))
  zero_mem' := (coeffTendsToZero_iff_isRestricted _).2 (isRestricted_zero _)
  algebraMap_mem' c := by
    show CoeffTendsToZero _
    rw [MvPowerSeries.algebraMap_apply]
    exact (coeffTendsToZero_iff_isRestricted _).2 (isRestricted_C _ _)

theorem mem_tateAlgebra_iff {f : MvPowerSeries (Fin e) Ω} : f ∈ tateAlgebra Ω e ↔ CoeffTendsToZero f := Iff.rfl

theorem coeffTendsToZero_pow {g : MvPowerSeries (Fin e) Ω} (hg : CoeffTendsToZero g) (k : ℕ) : CoeffTendsToZero (g ^ k) :=
  mem_tateAlgebra_iff.1 (pow_mem (mem_tateAlgebra_iff.2 hg) k)

theorem norm_coeff_mul_le {f g : MvPowerSeries (Fin e) Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ m, ‖coeff m f‖ ≤ a) (hg : ∀ m, ‖coeff m g‖ ≤ b) (m : Fin e →₀ ℕ) :
    ‖coeff m (f * g)‖ ≤ a * b := by
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun p _ => ?_
  rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

theorem norm_coeff_pow_le {g : MvPowerSeries (Fin e) Ω} {s : ℝ} (hs : 0 ≤ s) (hg : ∀ m, ‖coeff m g‖ ≤ s) :
    ∀ k m, ‖coeff m (g ^ k)‖ ≤ s ^ k := by
  classical
  intro k
  induction k with
  | zero => intro m; simp only [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ih => intro m; rw [pow_succ, pow_succ]; exact norm_coeff_mul_le (pow_nonneg hs k) hs ih hg m

variable [CompleteSpace Ω]

theorem exists_inv_one_sub_of_norm_coeff_lt_one {g : MvPowerSeries (Fin e) Ω} (hg : CoeffTendsToZero g) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hb : ∀ m, ‖coeff m g‖ ≤ s) : ∃ u, CoeffTendsToZero u ∧ (1 - g) * u = 1 := by
  classical
  have hpow := norm_coeff_pow_le hs0 hb
  have hsum : ∀ m, Summable fun k : ℕ => coeff m (g ^ k) := by
    intro m
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    have : Tendsto (fun k : ℕ => s ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
    exact squeeze_zero_norm (fun k => hpow k m) this
  let u : MvPowerSeries (Fin e) Ω := fun m => ∑' k : ℕ, coeff m (g ^ k)
  have hu : ∀ m, coeff m u = ∑' k : ℕ, coeff m (g ^ k) := fun m => rfl
  refine ⟨u, ?_, ?_⟩
  · unfold CoeffTendsToZero
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ : ∃ K : ℕ, s ^ K < ε / 2 := exists_pow_lt_of_lt_one (half_pos hε) hs1
    have hev : ∀ᶠ m in cofinite, ∀ k ∈ Finset.range K, ‖coeff m (g ^ k)‖ < ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact (coeffTendsToZero_pow hg k).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hev] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hu]
    refine lt_of_le_of_lt (norm_tsum_le_of_forall_norm_le (half_pos hε).le fun k => ?_) (half_lt_self hε)
    by_cases hk : k < K
    · exact (hm k (Finset.mem_range.2 hk)).le
    · exact (hpow k m).trans ((pow_le_pow_of_le_one hs0 hs1.le (not_lt.1 hk)).trans hK.le)
  · ext n
    have h2 : coeff n (g * u) = ∑' k : ℕ, coeff n (g ^ (k + 1)) := by
      simp_rw [pow_succ', MvPowerSeries.coeff_mul, hu, ← tsum_mul_left]
      rw [Summable.tsum_finsetSum (fun p _ => (hsum _).mul_left _)]
    rw [sub_mul, one_mul, map_sub, h2, hu, (hsum n).tsum_eq_zero_add, pow_zero]
    ring

theorem norm_prod_pow_le_one {Y : Fin e → Ω} (hY : ∀ i, ‖Y i‖ ≤ 1) (m : Fin e →₀ ℕ) : ‖∏ i, Y i ^ m i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hY i)

theorem summable_coeff_mul_prod_pow {f : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) {Y : Fin e → Ω} (hY : ∀ i, ‖Y i‖ ≤ 1) :
    Summable fun m : Fin e →₀ ℕ => coeff m f * ∏ i, Y i ^ m i :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun m => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one hY m)) hf)

theorem norm_evalRestricted_le {f : MvPowerSeries (Fin e) Ω} {Y : Fin e → Ω} (hY : ∀ i, ‖Y i‖ ≤ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ∀ m, ‖coeff m f‖ ≤ r) : ‖evalRestricted f Y‖ ≤ r :=
  norm_tsum_le_of_forall_norm_le hr0 fun m => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one hY m)).trans (hr m)

theorem evalRestricted_add {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) {Y : Fin e → Ω}
    (hY : ∀ i, ‖Y i‖ ≤ 1) : evalRestricted (f + g) Y = evalRestricted f Y + evalRestricted g Y := by
  unfold evalRestricted
  simp only [map_add, add_mul]
  exact (summable_coeff_mul_prod_pow hf hY).tsum_add (summable_coeff_mul_prod_pow hg hY)

theorem evalRestricted_sub {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) {Y : Fin e → Ω}
    (hY : ∀ i, ‖Y i‖ ≤ 1) : evalRestricted (f - g) Y = evalRestricted f Y - evalRestricted g Y := by
  unfold evalRestricted
  simp only [map_sub, sub_mul]
  exact (summable_coeff_mul_prod_pow hf hY).tsum_sub (summable_coeff_mul_prod_pow hg hY)

theorem evalRestricted_mul {f g : MvPowerSeries (Fin e) Ω} (hf : CoeffTendsToZero f) (hg : CoeffTendsToZero g) {Y : Fin e → Ω}
    (hY : ∀ i, ‖Y i‖ ≤ 1) : evalRestricted (f * g) Y = evalRestricted f Y * evalRestricted g Y := by
  unfold evalRestricted
  have ha := summable_coeff_mul_prod_pow hf hY
  have hb := summable_coeff_mul_prod_pow hg hY
  have hab : Summable fun x : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) =>
      (coeff x.1 f * ∏ i, Y i ^ x.1 i) * (coeff x.2 g * ∏ i, Y i ^ x.2 i) := by
    have h0 := tendsto_mul_cofinite_nhds_zero ha.tendsto_cofinite_zero hb.tendsto_cofinite_zero
    exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h0
  rw [ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hab]
  congr 1; ext n
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem evalRestricted_C (c : Ω) (Y : Fin e → Ω) : evalRestricted (MvPowerSeries.C c : MvPowerSeries (Fin e) Ω) Y = c := by
  classical
  unfold evalRestricted
  rw [tsum_eq_single 0]
  · simp [MvPowerSeries.coeff_C]
  · intro m hm; simp [MvPowerSeries.coeff_C, hm]

theorem evalRestricted_X (b : Fin e) (Y : Fin e → Ω) : evalRestricted (MvPowerSeries.X b : MvPowerSeries (Fin e) Ω) Y = Y b := by
  classical
  unfold evalRestricted
  rw [tsum_eq_single (Finsupp.single b 1)]
  · simp only [MvPowerSeries.coeff_X, if_pos rfl, one_mul]
    rw [Finset.prod_eq_single b]
    · simp
    · intro i _ hi; simp [Finsupp.single_apply, Ne.symm hi]
    · simp
  · intro m hm; simp [MvPowerSeries.coeff_X, hm]

theorem coeffTendsToZero_C (c : Ω) : CoeffTendsToZero (MvPowerSeries.C c : MvPowerSeries (Fin e) Ω) := (coeffTendsToZero_iff_isRestricted _).2 (isRestricted_C _ _)

theorem coeffTendsToZero_X (b : Fin e) : CoeffTendsToZero (MvPowerSeries.X b : MvPowerSeries (Fin e) Ω) := by
  classical
  refine coeffTendsToZero_of_finite_support ((Set.finite_singleton (Finsupp.single b 1)).subset ?_)
  intro m hm
  simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_X] at hm
  simp only [Set.mem_singleton_iff]
  by_contra h; exact hm (if_neg h)

noncomputable def tateX (b : Fin e) : tateAlgebra Ω e := ⟨MvPowerSeries.X b, coeffTendsToZero_X b⟩

noncomputable def evalAlgHom (Y : Fin e → Ω) (hY : ∀ i, ‖Y i‖ ≤ 1) : tateAlgebra Ω e →ₐ[Ω] Ω where
  toFun f := evalRestricted (f : MvPowerSeries (Fin e) Ω) Y
  map_one' := by
    have := evalRestricted_C (e := e) 1 Y
    rwa [map_one] at this
  map_mul' f g := evalRestricted_mul (mem_tateAlgebra_iff.1 f.2) (mem_tateAlgebra_iff.1 g.2) hY
  map_zero' := by simp [evalRestricted]
  map_add' f g := evalRestricted_add (mem_tateAlgebra_iff.1 f.2) (mem_tateAlgebra_iff.1 g.2) hY
  commutes' c := by
    show evalRestricted ((algebraMap Ω (tateAlgebra Ω e) c : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω) Y = c
    rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]
    simpa using evalRestricted_C (e := e) c Y

theorem evalAlgHom_apply (Y : Fin e → Ω) (hY : ∀ i, ‖Y i‖ ≤ 1) (f : tateAlgebra Ω e) :
    evalAlgHom Y hY f = evalRestricted (f : MvPowerSeries (Fin e) Ω) Y := rfl

theorem norm_algHom_le (χ : tateAlgebra Ω e →ₐ[Ω] Ω) (f : tateAlgebra Ω e) {r : ℝ}
    (hr : ∀ m, ‖coeff m (f : MvPowerSeries (Fin e) Ω)‖ ≤ r) : ‖χ f‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hc0 : χ f ≠ 0 := by intro h; rw [h, norm_zero] at hlt; linarith
  have hcpos : 0 < ‖χ f‖ := norm_pos_iff.2 hc0
  have hgb : ∀ m, ‖coeff m (((χ f)⁻¹ • f : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω)‖ ≤ r / ‖χ f‖ := by
    intro m
    have : (((χ f)⁻¹ • f : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω) = (χ f)⁻¹ • (f : MvPowerSeries (Fin e) Ω) := rfl
    rw [this, MvPowerSeries.coeff_smul, norm_mul, norm_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hr m) hcpos.le
  obtain ⟨u, hu, hu1⟩ := exists_inv_one_sub_of_norm_coeff_lt_one (mem_tateAlgebra_iff.1 ((χ f)⁻¹ • f).2) (div_nonneg hr0 hcpos.le)
    ((div_lt_one hcpos).2 hlt) hgb
  have h1 : (1 - (χ f)⁻¹ • f) * (⟨u, hu⟩ : tateAlgebra Ω e) = 1 := Subtype.ext hu1
  have h2 : χ (1 - (χ f)⁻¹ • f) = 0 := by
    rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ hc0, sub_self]
  have := congrArg χ h1
  rw [map_mul, h2, zero_mul, map_one] at this
  exact zero_ne_one this

noncomputable def tateMonomial (m : Fin e →₀ ℕ) (a : Ω) : tateAlgebra Ω e := algebraMap Ω (tateAlgebra Ω e) a * ∏ i, tateX i ^ m i

theorem coe_tateMonomial (m : Fin e →₀ ℕ) (a : Ω) :
    ((tateMonomial m a : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω) = MvPowerSeries.monomial m a := by
  rw [MvPowerSeries.monomial_eq', Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [tateMonomial, tateX, MvPowerSeries.algebraMap_apply]

theorem algHom_tateMonomial (φ : tateAlgebra Ω e →ₐ[Ω] Ω) (m : Fin e →₀ ℕ) (a : Ω) :
    φ (tateMonomial m a) = a * ∏ i, φ (tateX i) ^ m i := by
  simp [tateMonomial, map_prod, map_pow]

theorem algHom_eq_evalRestricted (χ : tateAlgebra Ω e →ₐ[Ω] Ω) (f : tateAlgebra Ω e) :
    χ f = evalRestricted (f : MvPowerSeries (Fin e) Ω) (fun b => χ (tateX b)) := by
  classical
  have hY : ∀ b, ‖χ (tateX b)‖ ≤ 1 := fun b => norm_algHom_le χ (tateX b) fun m => by
    simp only [tateX, MvPowerSeries.coeff_X]; split_ifs <;> simp
  set Y : Fin e → Ω := fun b => χ (tateX b) with hYdef
  have hX : ∀ b, evalAlgHom Y hY (tateX b) = χ (tateX b) := fun b => by rw [evalAlgHom_apply]; exact evalRestricted_X b Y
  rw [← evalAlgHom_apply Y hY f]
  by_contra hne
  have hd : 0 < ‖χ f - evalAlgHom Y hY f‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ε := ‖χ f - evalAlgHom Y hY f‖ / 2 with hε
  have hε0 : 0 < ε := half_pos hd
  have hfin : {m | ¬ ‖coeff m (f : MvPowerSeries (Fin e) Ω)‖ < ε}.Finite :=
    Filter.eventually_cofinite.1 ((mem_tateAlgebra_iff.1 f.2).eventually (gt_mem_nhds hε0))
  set S := hfin.toFinset
  set p : tateAlgebra Ω e := ∑ m ∈ S, tateMonomial m (coeff m (f : MvPowerSeries (Fin e) Ω))
  have hp : χ p = evalAlgHom Y hY p := by
    simp only [p, map_sum, algHom_tateMonomial, hX]
  have hcoef : ∀ m, ‖coeff m ((f - p : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω)‖ ≤ ε := by
    intro m
    have hcp : coeff m ((p : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω) =
        if m ∈ S then coeff m (f : MvPowerSeries (Fin e) Ω) else 0 := by
      simp only [p]
      rw [show ((∑ m ∈ S, tateMonomial m (coeff m (f : MvPowerSeries (Fin e) Ω)) : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω)
          = ∑ m ∈ S, MvPowerSeries.monomial m (coeff m (f : MvPowerSeries (Fin e) Ω)) by
        rw [← Finset.sum_congr rfl (fun m _ => coe_tateMonomial m _)]; simp]
      rw [map_sum]
      simp only [MvPowerSeries.coeff_monomial]
      rw [Finset.sum_ite_eq S m]
    have : ((f - p : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω) = (f : MvPowerSeries (Fin e) Ω) - (p : MvPowerSeries (Fin e) Ω) := rfl
    rw [this, map_sub, hcp]
    split_ifs with hm
    · simp [hε0.le]
    · have : ‖coeff m (f : MvPowerSeries (Fin e) Ω)‖ < ε := by
        by_contra h; exact hm (hfin.mem_toFinset.2 h)
      simpa using this.le
  have h1 := norm_algHom_le χ (f - p) hcoef
  have h2 : ‖evalAlgHom Y hY (f - p)‖ ≤ ε := norm_evalRestricted_le hY hε0.le hcoef
  have h3 : χ f - evalAlgHom Y hY f = χ (f - p) - evalAlgHom Y hY (f - p) := by
    rw [map_sub, map_sub, hp]; ring
  have h4 : ‖χ f - evalAlgHom Y hY f‖ ≤ ε := by
    rw [h3, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
  rw [hε] at h4
  linarith

variable [IsAlgClosed Ω]

theorem setOf_evalRestricted_eq_finite_and_nonempty {e : ℕ} (Φ : Fin e → MvPowerSeries (Fin e) Ω) (y : Fin e → Ω)
    (hΦ : ∀ i, IsIntegralRestricted (Φ i))
    (h1 : (∃ (N : ℕ) (w : Fin N → MvPowerSeries (Fin e) Ω), (∀ j, CoeffTendsToZero (w j)) ∧
      ∀ h : MvPowerSeries (Fin e) Ω, CoeffTendsToZero h → ∃ (q : Fin e → MvPowerSeries (Fin e) Ω) (μ : Fin N → Ω),
        (∀ i, CoeffTendsToZero (q i)) ∧ h = ∑ i, q i * (Φ i - MvPowerSeries.C (y i)) + ∑ j, μ j • w j))
    (h2 : (¬ ∃ q : Fin e → MvPowerSeries (Fin e) Ω, (∀ i, CoeffTendsToZero (q i)) ∧
      ∑ i, q i * (Φ i - MvPowerSeries.C (y i)) = 1)) :
    {Y : Fin e → Ω | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, evalRestricted (Φ i) Y = y i}.Finite ∧
    {Y : Fin e → Ω | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, evalRestricted (Φ i) Y = y i}.Nonempty := by
  classical
  have hΦT : ∀ i, Φ i ∈ tateAlgebra Ω e := fun i => (hΦ i).2
  have hGT : ∀ i, Φ i - MvPowerSeries.C (y i) ∈ tateAlgebra Ω e := fun i => sub_mem (hΦT i) (coeffTendsToZero_C (y i))
  let G : Fin e → tateAlgebra Ω e := fun i => ⟨_, hGT i⟩
  let J : Ideal (tateAlgebra Ω e) := Ideal.span (Set.range G)
  obtain ⟨N, w, hw, hdec⟩ := h1
  have hfinQ : ∀ I : Ideal (tateAlgebra Ω e), J ≤ I → Module.Finite Ω (tateAlgebra Ω e ⧸ I) := by
    intro I hJI
    let W : Fin N → tateAlgebra Ω e ⧸ I := fun j => Ideal.Quotient.mkₐ Ω I ⟨w j, hw j⟩
    refine ⟨⟨Finset.univ.image W, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    rintro x -
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective Ω I x
    obtain ⟨q, μ, hq, hh⟩ := hdec h.1 h.2
    have heq : h = ∑ i, (⟨q i, hq i⟩ : tateAlgebra Ω e) * G i + ∑ j, μ j • (⟨w j, hw j⟩ : tateAlgebra Ω e) := by
      apply Subtype.ext
      rw [hh]
      simp [G]
    have hG0 : ∀ i, Ideal.Quotient.mkₐ Ω I (G i) = 0 := fun i => by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hJI (Ideal.subset_span ⟨i, rfl⟩)
    rw [heq, map_add, map_sum, map_sum]
    simp only [map_mul, hG0, mul_zero, Finset.sum_const_zero, zero_add, map_smul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hone : (1 : tateAlgebra Ω e) ∉ J := by
    intro h1J
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1J
    apply h2
    refine ⟨fun i => ((c i : tateAlgebra Ω e) : MvPowerSeries (Fin e) Ω), fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [G] using this
  have hJ : J ≠ ⊤ := fun h => hone (h ▸ Submodule.mem_top)
  refine ⟨?_, ?_⟩
  · have : Module.Finite Ω (tateAlgebra Ω e ⧸ J) := hfinQ J le_rfl
    let S := {Y : Fin e → Ω | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, evalRestricted (Φ i) Y = y i}
    have hker : ∀ Y (hY : Y ∈ S), ∀ a ∈ J, evalAlgHom Y hY.1 a = 0 := by
      intro Y hY a ha
      have hle : J ≤ RingHom.ker (evalAlgHom Y hY.1) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        show evalRestricted (Φ i - MvPowerSeries.C (y i)) Y = 0
        rw [evalRestricted_sub (hΦT i) (coeffTendsToZero_C _) hY.1, evalRestricted_C, hY.2 i, sub_self]
      exact hle ha
    let ψ : S → (tateAlgebra Ω e ⧸ J →ₐ[Ω] Ω) := fun Y => Ideal.Quotient.liftₐ J (evalAlgHom Y.1 Y.2.1) (hker Y.1 Y.2)
    have hψ : Function.Injective ψ := by
      intro Y Y' hYY
      apply Subtype.ext; funext b
      have := congrArg (fun φ => φ (Ideal.Quotient.mk J (tateX b))) hYY
      simp only [ψ, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk] at this
      have h1 := evalRestricted_X b Y.1
      have h2 := evalRestricted_X b Y'.1
      exact h1.symm.trans (this.trans h2)
    exact Set.finite_coe_iff.1 (Finite.of_injective ψ hψ)
  · obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    have : M.IsPrime := hM.isPrime
    have : Module.Finite Ω (tateAlgebra Ω e ⧸ M) := hfinQ M hJM
    have : Algebra.IsIntegral Ω (tateAlgebra Ω e ⧸ M) := Algebra.IsIntegral.of_finite Ω _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := tateAlgebra Ω e ⧸ M)
    let eK : Ω ≃ₐ[Ω] tateAlgebra Ω e ⧸ M := AlgEquiv.ofBijective (Algebra.ofId Ω _) hbij
    let χ : tateAlgebra Ω e →ₐ[Ω] Ω := eK.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω M)
    have hχG : ∀ i, χ (G i) = 0 := by
      intro i
      simp only [χ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hJM (Ideal.subset_span ⟨i, rfl⟩)), map_zero]
    refine ⟨fun b => χ (tateX b), fun b => norm_algHom_le χ (tateX b) fun m => ?_, fun i => ?_⟩
    · simp only [tateX, MvPowerSeries.coeff_X]; split_ifs <;> simp
    · have hc := algHom_eq_evalRestricted χ ⟨Φ i, hΦT i⟩
      have hsplit : (⟨Φ i, hΦT i⟩ : tateAlgebra Ω e) = G i + algebraMap Ω (tateAlgebra Ω e) (y i) := by
        apply Subtype.ext; simp [G, MvPowerSeries.algebraMap_apply]
      have hv : χ ⟨Φ i, hΦT i⟩ = y i := by
        rw [hsplit, map_add, hχG, AlgHom.commutes, zero_add, Algebra.algebraMap_self_apply]
      rw [← hv]; exact hc.symm

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.KoszulTateAlgebra

theorem restrictedSystemFiberFiniteNonempty_of_isAlgClosed_complete {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
    (F₁ : Subfield Ω) (hF : IsCoefficientField F₁) : RestrictedSystemFiberFiniteNonempty F₁ := by
  intro e Φ P y k0 hΦ hred hk hP ⟨ybar, hy, hyi⟩
  have hF1 : ∀ x ∈ F₁, ‖x‖ ≤ 1 := fun x hx => by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (hF.1 x hx h0).le
  have hk' : ∀ i m, MvPolynomial.coeff m (P i) ∈ k0 := hk
  obtain ⟨h1, h2⟩ := exists_finite_complement_and_ne_top_of_reducesToPolynomial F₁ hF1 Φ P y ybar hΦ hred hy (finite_quotient_fiberIdeal k0 P ybar hk' hP hyi)
    (one_notMem_fiberIdeal k0 P ybar hk' hP hyi) (fun q hq => exists_koszul_relation_sub_C_of_algebraicIndependent k0 P ybar hk' hyi q hq)
  exact setOf_evalRestricted_eq_finite_and_nonempty Φ y hΦ h1 h2

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
