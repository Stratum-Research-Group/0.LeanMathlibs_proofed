import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealOperations
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PolynomialScalingCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ReesAlgebraPolynomial
import Mathlib.RingTheory.Polynomial.IsIntegral
noncomputable section
open scoped BigOperators Polynomial
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Polynomial
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

attribute [local instance] Polynomial.algebra

local instance (priority := high) instAlgebraValuationIntegerRatFunc : Algebra vk.integer (RatFunc K) := Algebra.ofSubsemiring vk.integer

abbrev polynomialToRatFunc (K : Type u) [Field K] : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)

def reesAlgebra (vk : Valuation k NNReal) (t0 S : Set K) : Subalgebra vk.integer (RatFunc K) :=
  Algebra.adjoin vk.integer ((fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C a)) '' t0 ∪ (fun s => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C s * X)) '' S)

theorem algebraMap_integer_eq_polynomialToRatFunc_C (r : vk.integer) : algebraMap vk.integer (RatFunc K) r = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C (algebraMap vk.integer K r)) := by
  rfl

def polynomialToRatFuncAlgHom (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] : K[X] →ₐ[vk.integer] RatFunc K :=
  { Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K with
    commutes' := fun r => (congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K) (Polynomial.algebraMap_apply (R := vk.integer) (A := K) r)).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.algebraMap_integer_eq_polynomialToRatFunc_C r).symm }

theorem reesAlgebra_eq_map_reesAlgebraPolynomial (t0 S : Set K) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S = (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial, AlgHom.map_adjoin, Set.image_union, Set.image_image, Set.image_image]; rfl

theorem reesAlgebra_fg {t0 S : Set K} (h0 : t0.Finite) (hS : S.Finite) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S).FG :=
  ⟨((h0.image _).union (hS.image _)).toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem C_pow_natDegree_mul_mem_reesAlgebraPolynomial {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A)
    {s0 : K} (hs0 : s0 ∈ S) (hs0A : s0 ∈ A) {q : K[X]} (hq : ∀ d, q.coeff d ∈ A) :
    C (s0 ^ q.natDegree) * q ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S := by
  suffices h : C (s0 ^ q.natDegree) * (∑ d ∈ Finset.range (q.natDegree + 1), C (q.coeff d) * X ^ d) ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S by rwa [← q.as_sum_range_C_mul_X_pow] at h
  rw [Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hd' : d ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  have e : C (s0 ^ q.natDegree) * (C (q.coeff d) * X ^ d) =
      C (q.coeff d * s0 ^ (q.natDegree - d)) * (C s0 * X) ^ d := by
    have hn : s0 ^ q.natDegree = s0 ^ (q.natDegree - d) * s0 ^ d := by rw [← pow_add, Nat.sub_add_cancel hd']
    rw [hn, C_mul, C_mul, C_pow, C_pow]; ring
  rw [e]
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_mem_reesAlgebraPolynomial ht (A.mul_mem (hq d) (A.pow_mem hs0A _)))
    ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).pow_mem (Algebra.subset_adjoin (Or.inr ⟨s0, hs0, rfl⟩)) d)

theorem exists_ne_zero_C_mul_coeff_mem {A : Subalgebra vk.integer K} (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (p : K[X]) :
    ∃ b ∈ A, b ≠ 0 ∧ ∀ d, (C b * p).coeff d ∈ A := by
  choose a ha b hb hb0 hab using hfrac
  refine ⟨∏ d ∈ Finset.range (p.natDegree + 1), b (p.coeff d), Subalgebra.prod_mem _ fun d _ => hb _,
    Finset.prod_ne_zero_iff.2 fun d _ => hb0 _, fun d => ?_⟩
  rw [coeff_C_mul]
  by_cases hd : d ∈ Finset.range (p.natDegree + 1)
  · rw [← Finset.mul_prod_erase _ _ hd]
    have e1 : p.coeff d * b (p.coeff d) = a (p.coeff d) := (eq_div_iff (hb0 _)).1 (hab _)
    rw [show b (p.coeff d) * (∏ x ∈ (Finset.range (p.natDegree + 1)).erase d, b (p.coeff x)) * p.coeff d =
      (∏ x ∈ (Finset.range (p.natDegree + 1)).erase d, b (p.coeff x)) * (p.coeff d * b (p.coeff d)) by ring, e1]
    exact A.mul_mem (Subalgebra.prod_mem _ fun x _ => hb _) (ha _)
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at hd; omega), mul_zero]; exact A.zero_mem

theorem fractionFieldEq_reesAlgebra (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {t0 S : Set K}
    (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) (hS0 : ∃ s ∈ S, s ≠ 0) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by
  intro x
  obtain ⟨s0, hs0, hs00⟩ := hS0
  have hs0A := hSA hs0
  have key : ∀ p : K[X], ∃ c : K, c ∈ A ∧ c ≠ 0 ∧ C c * p ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S := fun p => by
    obtain ⟨b, hbA, hb0, hbp⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.exists_ne_zero_C_mul_coeff_mem hA.2.1 p
    refine ⟨s0 ^ (C b * p).natDegree * b, A.mul_mem (A.pow_mem hs0A _) hbA, mul_ne_zero (pow_ne_zero _ hs00) hb0, ?_⟩
    rw [C_mul, mul_assoc]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_pow_natDegree_mul_mem_reesAlgebraPolynomial ht hs0 hs0A hbp
  obtain ⟨c1, hc1A, hc10, h1⟩ := key x.num
  obtain ⟨c2, hc2A, hc20, h2⟩ := key x.denom
  have hmem : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S := fun q hq => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra_eq_map_reesAlgebraPolynomial]; exact ⟨q, hq, rfl⟩
  have n1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C c1) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (C_ne_zero.2 hc10)
  have n2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C c2) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (C_ne_zero.2 hc20)
  have nd : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K x.denom ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 x.denom_ne_zero
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C c1 * x.num * C c2), hmem _ ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).mul_mem h1 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_mem_reesAlgebraPolynomial ht hc2A)),
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C c2 * x.denom * C c1), hmem _ ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).mul_mem h2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_mem_reesAlgebraPolynomial ht hc1A)), ?_, ?_⟩
  · rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero n2 nd) n1
  · conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [map_mul, map_mul, map_mul, map_mul]
    field_simp

theorem polynomialToRatFunc_injective : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K) := IsFractionRing.injective K[X] (RatFunc K)

theorem isIntegral_of_isIntegral_map_polynomialToRatFuncAlgHom (B' : Subalgebra vk.integer K[X]) {y : RatFunc K} (hy : IsIntegral (B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K)) y) :
    IsIntegral B' y := by
  let e := Subalgebra.equivMapOfInjective B' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective
  have h := IsIntegral.map_of_comp_eq (R := B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K)) (S := RatFunc K) (T := B') (U := RatFunc K)
    (e.symm : B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K) →+* B') (RingHom.id _) (RingHom.ext fun x => by
      show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K ((e.symm x : B') : K[X]) = (x : RatFunc K)
      have := Subalgebra.coe_equivMapOfInjective_apply B' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective (e.symm x)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm) hy
  simpa using h

theorem isIntegral_map_polynomialToRatFuncAlgHom_of_isIntegral (B' : Subalgebra vk.integer K[X]) {p : K[X]} (hp : IsIntegral B' p) :
    IsIntegral (B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K p) := by
  let e := Subalgebra.equivMapOfInjective B' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective
  exact IsIntegral.map_of_comp_eq (R := B') (S := K[X]) (T := B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K)) (U := RatFunc K)
    (e : B' →+* B'.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFuncAlgHom vk K)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K) (RingHom.ext fun x => rfl) hp

def coeffPolynomialSubalgebra (A : Subalgebra vk.integer K) : Subalgebra vk.integer K[X] where
  carrier := {q | ∀ d, q.coeff d ∈ A}
  mul_mem' := fun {p q} hp hq d => by
    rw [Set.mem_ofPred_eq] at hp hq; rw [coeff_mul]; exact Subalgebra.sum_mem A fun x _ => A.mul_mem (hp _) (hq _)
  add_mem' := fun {p q} hp hq d => by
    rw [Set.mem_ofPred_eq] at hp hq; rw [coeff_add]; exact A.add_mem (hp d) (hq d)
  algebraMap_mem' := fun r d => by
    rw [Polynomial.algebraMap_apply, coeff_C]; split_ifs
    · exact A.algebraMap_mem r
    · exact A.zero_mem

theorem reesAlgebraPolynomial_le_coeffPolynomialSubalgebra {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, ha, rfl⟩ | ⟨s, hs, rfl⟩) d
  · have haA : a ∈ A := by rw [← ht]; exact Algebra.subset_adjoin ha
    show (C a).coeff d ∈ A
    rw [coeff_C]; split_ifs
    · exact haA
    · exact A.zero_mem
  · show (C s * X).coeff d ∈ A
    rw [coeff_C_mul_X]; split_ifs
    · exact hSA hs
    · exact A.zero_mem

theorem exists_polynomial_of_isIntegral_reesAlgebra (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {t0 S : Set K}
    (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) {y : RatFunc K} (hy : IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) y) :
    ∃ p : K[X], y = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K p ∧ IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) p ∧ ∀ d, p.coeff d ∈ A := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra_eq_map_reesAlgebraPolynomial] at hy
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.isIntegral_of_isIntegral_map_polynomialToRatFuncAlgHom _ hy
  have h2 : IsIntegral K[X] y := h1.tower_top
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) p :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) K[X] (RatFunc K)) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective).1 h1
  refine ⟨p, rfl, h3, fun d => ?_⟩
  have h4 : IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A) p := IsIntegral.map_of_comp_eq (R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) (S := K[X]) (T := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A) (U := K[X])
    (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial_le_coeffPolynomialSubalgebra ht hSA) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S →+* Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A) (RingHom.id _) (RingHom.ext fun x => rfl) h3
  let f : A[X] →+* Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A := (mapRingHom (algebraMap A K)).codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A).toSubsemiring
    (fun q d => by rw [coe_mapRingHom, coeff_map]; exact (q.coeff d).2)
  have hbij : Function.Bijective f := by
    refine ⟨fun q q' h => map_injective (algebraMap A K) Subtype.val_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨q', hq'⟩ := (lifts_iff_coeff_lifts (f := algebraMap A K) q).2 fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩
    exact ⟨q', Subtype.ext hq'⟩
  let e := RingEquiv.ofBijective f hbij
  have h5 : IsIntegral A[X] p := by
    have := IsIntegral.map_of_comp_eq (R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A) (S := K[X]) (T := A[X]) (U := K[X])
      (e.symm : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.coeffPolynomialSubalgebra A →+* A[X]) (RingHom.id _) (RingHom.ext fun x => by
        show algebraMap A[X] K[X] (e.symm x) = (x : K[X])
        have hx : f (e.symm x) = x := e.apply_symm_apply x
        rw [← congrArg Subtype.val hx]; rfl) h4
    simpa using this
  exact hA.2.2 _ (h5.coeff d)

theorem mem_integralClosureIdeal_iff_isIntegral_reesAlgebra (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {t0 S : Set K}
    (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) {f : K} :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ↔ IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C f * X)) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mem_integralClosureIdeal_iff_isIntegral_reesAlgebraPolynomial hB hA ht hSA]
  refine ⟨fun h => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra_eq_map_reesAlgebraPolynomial]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.isIntegral_map_polynomialToRatFuncAlgHom_of_isIntegral _ h, fun h => ?_⟩
  obtain ⟨p, hp, hpi, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.exists_polynomial_of_isIntegral_reesAlgebra hB hA ht hSA h
  rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective hp]

theorem C_algebraMap_mem_reesAlgebraPolynomial_of_le_one {t0 S : Set K} {c : k} (hc : vk c ≤ 1) : C (algebraMap k K c) ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S := by
  have := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).algebraMap_mem (⟨c, hc⟩ : vk.integer)
  rwa [Polynomial.algebraMap_apply] at this

theorem polynomialToRatFunc_monomial_coeff_mem_normalization (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1)
    {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {t0 S : Set K}
    (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) {p : K[X]}
    (hp : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S)) (d : ℕ) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (monomial d (p.coeff d)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by
  have hN : ∀ y, y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) ↔ IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) y := fun y =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ y
  obtain ⟨p', hp', hpi, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.exists_polynomial_of_isIntegral_reesAlgebra hB hA ht hSA ((hN _).1 hp)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_injective hp'] at *
  let N : Set K[X] := {q | IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) q}
  have hσ : ∀ l : k, vk l = 1 → ∀ q ∈ N, q.comp (C (algebraMap k K l) * X) ∈ N := by
    intro l hl q hq
    let σ : K[X] →ₐ[vk.integer] K[X] := (aeval (C (algebraMap k K l) * X)).restrictScalars vk.integer
    have hle : (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).map σ ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, (⟨a, ha, rfl⟩ | ⟨s, hs, rfl⟩), rfl⟩
      · show aeval _ (C a) ∈ _
        rw [aeval_C]; exact Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
      · show aeval _ (C s * X) ∈ _
        rw [map_mul, aeval_C, aeval_X, show algebraMap K K[X] s * (C (algebraMap k K l) * X) =
          C (algebraMap k K l) * (C s * X) by rw [Polynomial.algebraMap_eq]; ring]
        exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_algebraMap_mem_reesAlgebraPolynomial_of_le_one hl.le) (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))
    let σr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S →+* Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S :=
      ((σ.comp (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S).val).codRestrict _ (fun x => hle ⟨x, x.2, rfl⟩) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S →ₐ[vk.integer] _)
    have := IsIntegral.map_of_comp_eq (R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) (S := K[X]) (T := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) (U := K[X])
      σr (σ : K[X] →+* K[X]) (RingHom.ext fun x => rfl) hq
    have e : (σ : K[X] →+* K[X]) q = q.comp (C (algebraMap k K l) * X) := by
      show aeval _ q = _; exact (comp_eq_aeval).symm
    rw [e] at this; exact this
  have hgr := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.monomial_coeff_mem_of_comp_C_mul_X_mem vk N isIntegral_zero (fun p hp q hq => IsIntegral.add hp hq)
    (fun c hc q hq => IsIntegral.mul
      (isIntegral_algebraMap (R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebraPolynomial vk t0 S) (A := K[X]) (x := ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.C_algebraMap_mem_reesAlgebraPolynomial_of_le_one hc⟩)) hq) hσ hΛ p' hpi d
  exact (hN _).2 (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra_eq_map_reesAlgebraPolynomial]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.isIntegral_map_polynomialToRatFuncAlgHom_of_isIntegral _ hgr)

theorem mul_mem_span {A : Subalgebra vk.integer K} {T : Set K} {a x : K} (ha : a ∈ A) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) :
    a * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  have := Submodule.smul_mem (Submodule.span A T) (⟨a, ha⟩ : A) (show x ∈ Submodule.span A T from hx)
  exact (by simpa [Subalgebra.smul_def] using this : a * x ∈ Submodule.span A T)

theorem mul_coeff_one (p q : K[X]) : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [add_comm]

theorem exists_finite_span_eq_span_integralClosureIdeal (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk)
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1)
    {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A) (hS0 : ∃ s ∈ S, s ≠ 0) :
    ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S) := by
  obtain ⟨t0f, ht0⟩ := hA.1
  set t0 : Set K := (t0f : Set K)
  have ht : Algebra.adjoin vk.integer t0 = A := ht0
  have hfg := hR (RatFunc K) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra_fg t0f.finite_toSet hSf) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.fractionFieldEq_reesAlgebra hB hA ht hSA hS0)
  obtain ⟨Gf, hG⟩ := hfg
  have hGint : ∀ g ∈ (Gf : Set (RatFunc K)), ∃ p : K[X], g = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K p ∧ ∀ d, p.coeff d ∈ A := fun g hg => by
    have hgN : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by rw [← hG]; exact Algebra.subset_adjoin hg
    obtain ⟨p, hp, -, hpA⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.exists_polynomial_of_isIntegral_reesAlgebra hB hA ht hSA ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ g).1 hgN)
    exact ⟨p, hp, hpA⟩
  choose! pg hpg using hGint
  refine ⟨(fun g => (pg g).coeff 1) '' (Gf : Set (RatFunc K)), (Gf.finite_toSet.image _), ?_⟩
  apply subset_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    apply Submodule.subset_span
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mem_integralClosureIdeal_iff_isIntegral_reesAlgebra hB hA ht hSA]
    have hgN : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (pg g) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by
      rw [← (hpg g hg).1, ← hG]; exact Algebra.subset_adjoin hg
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc_monomial_coeff_mem_normalization hB hΛ hA ht hSA hgN 1
    have e : monomial 1 ((pg g).coeff 1) = C ((pg g).coeff 1) * X := by
      rw [C_mul_X_eq_monomial]
    rw [e] at h1
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ _).1 h1
  · refine Submodule.span_le.2 fun f hf => ?_
    have hfN : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K (C f * X) ∈ Algebra.adjoin vk.integer (Gf : Set (RatFunc K)) := by
      rw [hG]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ _).2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mem_integralClosureIdeal_iff_isIntegral_reesAlgebra hB hA ht hSA).1 hf)
    have key : ∀ y ∈ Algebra.adjoin vk.integer (Gf : Set (RatFunc K)), ∃ p : K[X], y = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.polynomialToRatFunc K p ∧ p.coeff 0 ∈ A ∧
        p.coeff 1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A ((fun g => (pg g).coeff 1) '' (Gf : Set (RatFunc K))) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx => exact ⟨pg x, (hpg x hx).1, (hpg x hx).2 0, Submodule.subset_span ⟨x, hx, rfl⟩⟩
      | algebraMap r =>
        refine ⟨C (algebraMap vk.integer K r), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.algebraMap_integer_eq_polynomialToRatFunc_C r, by simpa using A.algebraMap_mem r, ?_⟩
        simp only [coeff_C, one_ne_zero, if_false]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        obtain ⟨p, rfl, hp0, hp1⟩ := hx
        obtain ⟨q, rfl, hq0, hq1⟩ := hy
        exact ⟨p + q, (map_add _ _ _).symm, by rw [coeff_add]; exact A.add_mem hp0 hq0,
          by rw [coeff_add]; exact Submodule.add_mem _ hp1 hq1⟩
      | mul x y _ _ hx hy =>
        obtain ⟨p, rfl, hp0, hp1⟩ := hx
        obtain ⟨q, rfl, hq0, hq1⟩ := hy
        refine ⟨p * q, (map_mul _ _ _).symm, by rw [mul_coeff_zero]; exact A.mul_mem hp0 hq0, ?_⟩
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mul_coeff_one]
        exact Submodule.add_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mul_mem_span hp0 hq1) (by rw [mul_comm]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mul_mem_span hq0 hp1)
    obtain ⟨p, hp, -, hp1⟩ := key _ hfN
    have e : C f * X = p := IsFractionRing.injective K[X] (RatFunc K) hp
    have : p.coeff 1 = f := by rw [← e]; simp
    rw [← this]; exact hp1

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ReesAlgebras
