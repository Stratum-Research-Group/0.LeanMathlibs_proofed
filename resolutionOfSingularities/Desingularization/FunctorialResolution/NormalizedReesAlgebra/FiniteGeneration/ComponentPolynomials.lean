import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
universe u

section

open Polynomial
open scoped nonZeroDivisors

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monic_X_pow_add_sum {S : Type*} [CommRing S] (n : ℕ) (c : ℕ → S) :
    (X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ (n - i) : S[X]).Monic := by
  nontriviality S
  apply monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast (by omega : n - i < n + 1)

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) (X : Submodule A K) (ν : ℕ × ℕ) : Prop :=
  ∀ h ∈ X, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν h ∈ S

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monomial_add (ν : ℕ × ℕ) (x y : K) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν (x + y) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x + _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y :=
  AddMonoidAlgebra.single_add _ _ _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_mul {S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))} {X Y : Submodule A K} {ν ν' : ℕ × ℕ}
    (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S X ν) (hY : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S Y ν') : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S (X * Y) (ν + ν') := by
  intro h hh
  refine Submodule.mul_induction_on hh (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · have := S.mul_mem (hX a ha) (hY b hb)
    rwa [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_mul] at this
  · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monomial_add]; exact S.add_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_one (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S (1 : Submodule A K) 0 := by
  intro h hh
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hh
  rw [← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_eq_bigradedMonomial_zero]; exact S.algebraMap_mem a

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_pow {S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))} {X : Submodule A K} {ν : ℕ × ℕ}
    (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S X ν) : ∀ m : ℕ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S (X ^ m) (m • ν)
  | 0 => by rw [pow_zero, zero_nsmul]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_one S
  | m + 1 => by rw [pow_succ, succ_nsmul]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_mul (liesInDegree_pow hX m) hX

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_span {S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))} {s : Set K} {ν : ℕ × ℕ}
    (hs : ∀ x ∈ s, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x ∈ S) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S (Submodule.span A s) ν := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial]
  | add x y _ _ hx hy => rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monomial_add]; exact S.add_mem hx hy
  | smul a x _ hx =>
    have e : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν (a • x) = a • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x := by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial]
    rw [e]; exact S.smul_mem hx a

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.integralOverSubmodule_of_mem {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · show (if i = 1 then -x else 0) ∈ N ^ i
    split_ifs with h
    · subst h; rw [pow_one]; exact N.neg_mem hx
    · exact Submodule.zero_mem _
  · simp

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.isIntegral_monomial_of_integralOverSubmodule (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) {N : Submodule A K} {ν : ℕ × ℕ}
    (hN : ∀ m : ℕ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree S (N ^ m) (m • ν)) {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) : IsIntegral S (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x) := by
  classical
  obtain ⟨n, a, ha, heq⟩ := hx
  let c : ℕ → S := fun i => ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ((i + 1) • ν) (a (i + 1)), hN _ _ (ha _)⟩
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ (n - i), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monic_X_pow_add_sum n c, ?_⟩
  have hc : ∀ i ∈ Finset.range (n + 1), (algebraMap S _ (c i)) * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x ^ (n - i) =
      AddMonoidAlgebra.singleAddHom ((n + 1) • ν) (a (i + 1) * x ^ (n - i)) := by
    intro i hi
    have hi' : (i + 1) + (n - i) = n + 1 := by have := Finset.mem_range.1 hi; omega
    show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ((i + 1) • ν) (a (i + 1)) * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x ^ (n - i) = _
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_mul, ← add_nsmul, hi']; rfl
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  rw [Finset.sum_congr rfl hc, ← map_sum, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_pow]
  show AddMonoidAlgebra.singleAddHom _ (x ^ (n + 1)) + _ = 0
  rw [← map_add, heq, map_zero]

end

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_const_of_integral_over_constants {E : Type u} [Field E] {r : ℕ} (z : FractionRing (MvPolynomial (Fin r) E)) (n : ℕ)
    (c : ℕ → E) (h : z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      algebraMap (MvPolynomial (Fin r) E) _ (MvPolynomial.C (c i)) * z ^ (n - i) = 0) :
    ∃ e : E, z = algebraMap (MvPolynomial (Fin r) E) _ (MvPolynomial.C e) := by
  classical
  have hz : IsIntegral (MvPolynomial (Fin r) E) z := by
    refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (MvPolynomial.C (c i)) * X ^ (n - i),
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monic_X_pow_add_sum n _, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    exact h
  obtain ⟨f, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  have hf : f ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), MvPolynomial.C (c i) * f ^ (n - i) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin r) E) (FractionRing (MvPolynomial (Fin r) E))
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using h
  have hfi : IsIntegral E f := by
    refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ (n - i), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.monic_X_pow_add_sum n c, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, MvPolynomial.algebraMap_eq]
    exact hf
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · obtain ⟨e, -, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (hfi.isUnit hf0)
    exact ⟨e, by rw [he]⟩

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

variable {A : Type u} [CommRing A] {r : ℕ}

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField (P : minimalPrimes A) : Type u := FractionRing (A ⧸ (P : Ideal A))

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials (P : minimalPrimes A) (r : ℕ) : Type u := MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions (P : minimalPrimes A) (r : ℕ) : Type u := FractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions (P : minimalPrimes A) (r : ℕ) : Type u := AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (ℕ × ℕ)

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField (P : minimalPrimes A) (r : ℕ) : Type u := FractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r)

noncomputable instance _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField.instField (P : minimalPrimes A) (r : ℕ) : Field (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) :=
  FractionRing.field (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r)

noncomputable instance _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField.instAlgebra (P : minimalPrimes A) (r : ℕ) : Algebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) :=
  inferInstanceAs (Algebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (FractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r)))

instance _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField.instIsFractionRing (P : minimalPrimes A) (r : ℕ) : IsFractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) :=
  inferInstanceAs (IsFractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (FractionRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r)))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants (P : minimalPrimes A) (r : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r)).comp MvPolynomial.C

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants_injective (P : minimalPrimes A) (r : ℕ) : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r) :=
  (IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r)).comp (MvPolynomial.C_injective _ _)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap (P : minimalPrimes A) (r : ℕ) : MvPolynomial (Fin r) A →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r)).comp (MvPolynomial.map (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P)))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_componentFractionField_eq_zero_iff (P : minimalPrimes A) (a : A) : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P) a = 0 ↔ a ∈ (P : Ideal A) := by
  rw [IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P),
    map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap_eq_zero_iff (P : minimalPrimes A) (f : MvPolynomial (Fin r) A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap P r f = 0 ↔ ∀ m, f.coeff m ∈ (P : Ideal A) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  constructor
  · intro h m
    have := congrArg (MvPolynomial.coeff m) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
    exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_componentFractionField_eq_zero_iff P _).1 this
  · intro h; ext m; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]; exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_componentFractionField_eq_zero_iff P _).2 (h m)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_annihilator_not_mem_minimalPrime [IsReduced A] [Finite (minimalPrimes A)] (P : minimalPrimes A) :
    ∃ t : A, t ∉ (P : Ideal A) ∧ ∀ a ∈ (P : Ideal A), t * a = 0 := by
  classical
  haveI := Fintype.ofFinite (minimalPrimes A)
  have hq : ∀ q : minimalPrimes A, ∃ t ∈ (q : Ideal A), q ≠ P → t ∉ (P : Ideal A) := by
    intro q
    by_cases hqP : q = P
    · exact ⟨0, Submodule.zero_mem _, fun h => (h hqP).elim⟩
    · have hnle : ¬ (q : Ideal A) ≤ P := by
        intro hle
        apply hqP
        have := P.2.2 ⟨q.2.1.1, bot_le⟩ hle
        exact Subtype.ext (le_antisymm hle this)
      obtain ⟨t, htq, htP⟩ := Set.not_subset.1 hnle
      exact ⟨t, htq, fun _ => htP⟩
  choose t ht htP using hq
  let s := Finset.univ.filter (· ≠ P)
  refine ⟨∏ q ∈ s, t q, ?_, ?_⟩
  · have : ∏ q ∈ s, t q ∈ (P : Ideal A).primeCompl :=
      Submonoid.prod_mem _ fun q hq => htP q (Finset.mem_filter.1 hq).2
    exact this
  · intro a ha
    have hmem : (∏ q ∈ s, t q) * a ∈ sInf (⊥ : Ideal A).minimalPrimes := by
      refine Ideal.mem_sInf.2 fun q hq => ?_
      by_cases hqP : (⟨q, hq⟩ : minimalPrimes A) = P
      · rw [← congrArg Subtype.val hqP] at ha
        exact Ideal.mul_mem_left _ _ ha
      · refine Ideal.mul_mem_right _ _ ?_
        have hdvd : t ⟨q, hq⟩ ∣ ∏ q ∈ s, t q :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqP⟩)
        obtain ⟨w, hw⟩ := hdvd
        rw [hw]; exact Ideal.mul_mem_right _ _ (ht ⟨q, hq⟩)
    rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hmem

variable [IsReduced A] [Finite (minimalPrimes A)]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.isUnit_componentPolynomialMap (P : minimalPrimes A) (s : (MvPolynomial (Fin r) A)⁰) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap P r (s : MvPolynomial (Fin r) A)) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  obtain ⟨t, htP, ht⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_annihilator_not_mem_minimalPrime P
  have h0 : MvPolynomial.C t * (s : MvPolynomial (Fin r) A) = 0 := by
    ext m; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply]; exact ht _ ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap_eq_zero_iff P _).1 h m)
  have h1 : MvPolynomial.C t = (0 : MvPolynomial (Fin r) A) := (mem_nonZeroDivisors_iff_right.1 s.2) _ h0
  rw [MvPolynomial.C_eq_zero] at h1
  exact htP (h1 ▸ Submodule.zero_mem _)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions (P : minimalPrimes A) (r : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r :=
  IsLocalization.lift (M := (MvPolynomial (Fin r) A)⁰) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.isUnit_componentPolynomialMap P)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap (P : minimalPrimes A) (f : MvPolynomial (Fin r) A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap P r f := IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base (P : minimalPrimes A) (a : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P) a) := by
  rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap, MvPolynomial.algebraMap_eq,
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap, RingHom.comp_apply, MvPolynomial.map_C]; rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.eq_zero_of_toComponentRationalFunctions_eq_zero (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ P : minimalPrimes A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x = 0) : x = 0 := by
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.surj (MvPolynomial (Fin r) A)⁰ x
  have hf : f = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero_apply]
    have hmem : f.coeff m ∈ sInf (⊥ : Ideal A).minimalPrimes := by
      refine Ideal.mem_sInf.2 fun P hP => ?_
      have := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions ⟨P, hP⟩ r) hs
      rw [map_mul, h, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap] at this
      exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentPolynomialMap_eq_zero_iff ⟨P, hP⟩ f).1 this.symm m
    rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hmem
  simp only [hf, map_zero] at hs
  exact (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s).mul_left_eq_zero.1 hs

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField (P : minimalPrimes A) (r : ℕ) : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r)).comp (AddMonoidAlgebra.mapRingHom _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial (P : minimalPrimes A) (ν : ℕ × ℕ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x) = algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) (AddMonoidAlgebra.single ν (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x)) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.eq_zero_of_toBigradedFractionField_eq_zero (z : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) (h : ∀ P : minimalPrimes A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r z = 0) : z = 0 := by
  apply AddMonoidAlgebra.ext
  ext m
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.eq_zero_of_toComponentRationalFunctions_eq_zero (A := A) _ fun P => ?_
  have h1 : AddMonoidAlgebra.mapRingHom _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r) z = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r))).1 (h P)
  have := congrArg (fun w => AddMonoidAlgebra.coeff w m) h1
  simpa [AddMonoidAlgebra.coeff_mapRingHom] using this

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
