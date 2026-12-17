import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem pow_mem_piece {l : ℕ} (G : TorusGrading k K' l) {x : K'} {n : Fin l → ℤ} (hx : x ∈ G.pc n) (m : ℕ) :
    x ^ m ∈ G.pc (m • n) := by
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact G.one
  | succ m ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem prod_mem_piece {l : ℕ} (G : TorusGrading k K' l) {ι : Type*} (s : Finset ι) (f : ι → K') (g : ι → Fin l → ℤ)
    (h : ∀ i ∈ s, f i ∈ G.pc (g i)) : ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_pow_mem_piece {l : ℕ} (G : TorusGrading k K' l) (v : Fin l → K') (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (e : Fin l →₀ ℕ) : ∏ i, v i ^ e i ∈ G.pc (fun i => (e i : ℤ)) := by
  have h := prod_mem_piece G Finset.univ (fun i => v i ^ e i) (fun i => e i • Pi.single i (1 : ℤ))
    (fun i _ => pow_mem_piece G (hdegv i) (e i))
  convert h using 2
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem sum_filter_ne_eq_zero_of_mem_piece {l : ℕ} (G : TorusGrading k K' l) {ι : Type*} (s : Finset ι) (deg : ι → Fin l → ℤ) (x : ι → K')
    (hx : ∀ i ∈ s, x i ∈ G.pc (deg i)) (n : Fin l → ℤ)
    (hsum : ∑ i ∈ s.filter (fun i => deg i ≠ n), x i ∈ G.pc n) :
    ∑ i ∈ s.filter (fun i => deg i ≠ n), x i = 0 := by
  have hdis := G.indep.disjoint_biSup (x := n) (y := {j | j ≠ n}) (fun h => h rfl)
  have hmem : ∑ i ∈ s.filter (fun i => deg i ≠ n), x i ∈ ⨆ j ∈ {j | j ≠ n}, G.pc j := by
    refine Submodule.sum_mem _ fun i hi => ?_
    obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi
    exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ n}) => G.pc j) (deg i) hne) (hx i his)
  exact (Submodule.disjoint_def.1 hdis) _ hsum hmem

noncomputable def twistFactor {C : Type*} [Field C] {l : ℕ} (t : Fin l → C) (n : Fin l → ℤ) : C := ∏ i, t i ^ n i

theorem twistFactor_add {C : Type*} [Field C] {l : ℕ} {t : Fin l → C} (ht : ∀ i, t i ≠ 0) (a b : Fin l → ℤ) :
    twistFactor t (a + b) = twistFactor t a * twistFactor t b := by
  simp only [twistFactor, Pi.add_apply, zpow_add₀ (ht _), Finset.prod_mul_distrib]

theorem twistFactor_nsmul {C : Type*} [Field C] {l : ℕ} (t : Fin l → C) (a : Fin l → ℤ) (M : ℕ) :
    twistFactor t (M • a) = twistFactor t a ^ M := by
  simp only [twistFactor, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

theorem twistFactor_zero {C : Type*} [Field C] {l : ℕ} (t : Fin l → C) : twistFactor t 0 = 1 := by simp [twistFactor]

theorem twistFactor_ne_zero {C : Type*} [Field C] {l : ℕ} {t : Fin l → C} (ht : ∀ i, t i ≠ 0) (a : Fin l → ℤ) : twistFactor t a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht i)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem evalToField_monomial (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (d : Fin l →₀ ℕ) (c : A) :
    LaurentSubalgebraEvaluation.evalToField A v (MvPolynomial.monomial d c) = algebraMap K K' (c : K) * ∏ i, v i ^ d i := by
  rw [MvPolynomial.monomial_eq, map_mul, LaurentSubalgebraEvaluation.evalToField_C, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
  simp only [map_pow, LaurentSubalgebraEvaluation.evalToField_X]

theorem apply_eq_mul_twistFactor_of_mem_piece (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (G : TorusGrading k K' l) (hdeg0 : ∀ a : K, algebraMap K K' a ∈ G.pc 0) (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    {C : Type*} [Field C] (e e' : LaurentSubalgebraEvaluation.laurentSubalgebra A πB v →+* C) (t : Fin l → C) (ht : ∀ i, t i ≠ 0)
    (hA : ∀ a : A, e' (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.C a)) = e (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.C a)))
    (hvt : ∀ i, e' (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.X i)) = e (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.X i)) * t i)
    (hπ : e (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.C πB)) ≠ 0) (hv0 : ∀ i, e (LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v (MvPolynomial.X i)) ≠ 0)
    (x : LaurentSubalgebraEvaluation.laurentSubalgebra A πB v) (m : Fin l → ℤ) (hx : (x : K') ∈ G.pc m) :
    e' x = e x * twistFactor t m := by
  classical
  set ι := LaurentSubalgebraEvaluation.evalToLaurentSubalgebra A πB v with hι
  have hπ0 : (πB : K) ≠ 0 := by
    intro h0; apply hπ
    have : ι (MvPolynomial.C πB) = 0 := Subtype.ext (by simp [ι, LaurentSubalgebraEvaluation.evalToField_C, h0])
    rw [this, map_zero]
  have hmono : ∀ (d : Fin l →₀ ℕ) (c : A), e' (ι (MvPolynomial.monomial d c)) =
      e (ι (MvPolynomial.monomial d c)) * twistFactor t (fun i => (d i : ℤ)) := by
    intro d c
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [map_mul, map_prod, map_pow, hA, hvt, mul_pow, Finset.prod_mul_distrib, twistFactor, zpow_natCast]
    ring
  obtain ⟨F, M, hF⟩ := LaurentSubalgebraEvaluation.exists_mul_pow_constMulProdX_eq_evalToField A πB v hπ0 (fun i => hv.ne_zero i) x x.2
  set D := LaurentSubalgebraEvaluation.constMulProdX A πB l with hDdef
  have hxD : x * ι D ^ M = ι F :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow, LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra, LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra]; exact hF)
  let one : Fin l → ℤ := ∑ i, Pi.single i (1 : ℤ)
  have hone : ∀ i, one i = 1 := fun i => by simp [one, Finset.sum_apply, Pi.single_apply]
  have hD : ((ι D : LaurentSubalgebraEvaluation.laurentSubalgebra A πB v) : K') ∈ G.pc (0 + one) := by
    rw [LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra, hDdef, LaurentSubalgebraEvaluation.evalToField_constMulProdX]
    exact G.mul _ _ _ _ (hdeg0 _) (prod_mem_piece G Finset.univ v _ fun i _ => hdegv i)
  set m' := m + M • (0 + one) with hm'
  have hFdeg : ((ι F : LaurentSubalgebraEvaluation.laurentSubalgebra A πB v) : K') ∈ G.pc m' := by
    rw [← hxD, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact G.mul _ _ _ _ hx (pow_mem_piece G hD M)
  have hterm : ∀ d, LaurentSubalgebraEvaluation.evalToField A v (MvPolynomial.monomial d (F.coeff d)) ∈ G.pc (fun i => (d i : ℤ)) := by
    intro d; rw [evalToField_monomial]
    simpa using G.mul _ _ _ _ (hdeg0 ((F.coeff d : A) : K)) (prod_pow_mem_piece G v hdegv d)
  have hsumF : ∑ d ∈ F.support, LaurentSubalgebraEvaluation.evalToField A v (MvPolynomial.monomial d (F.coeff d)) =
      ((ι F : LaurentSubalgebraEvaluation.laurentSubalgebra A πB v) : K') := by
    rw [hι, LaurentSubalgebraEvaluation.coe_evalToLaurentSubalgebra]; conv_rhs => rw [F.as_sum]
    rw [map_sum]
  have hoff := sum_filter_ne_eq_zero_of_mem_piece G F.support (fun d => fun i => (d i : ℤ)) _ (fun d _ => hterm d) m' (by
    have e1 := Finset.sum_filter_add_sum_filter_not F.support (fun d => (fun i => (d i : ℤ)) ≠ m')
      (fun d => LaurentSubalgebraEvaluation.evalToField A v (MvPolynomial.monomial d (F.coeff d)))
    rw [hsumF] at e1
    rw [eq_sub_of_add_eq e1]
    refine sub_mem hFdeg (Submodule.sum_mem _ fun d hd => ?_)
    have := (Finset.mem_filter.1 hd).2
    rw [not_not] at this
    rw [← this]; exact hterm d)
  have hc0 : ∀ d ∈ F.support, (fun i => (d i : ℤ)) ≠ m' → F.coeff d = 0 := by
    intro d hd hne
    rw [← map_sum] at hoff
    have h0 := LaurentSubalgebraEvaluation.evalToField_injective_of_algebraicIndependent A hv (hoff.trans (map_zero _).symm)
    have := congrArg (MvPolynomial.coeff d) h0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero_apply] at this
    rw [Finset.sum_eq_single d (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_filter.2 ⟨hd, hne⟩) h), MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact this
  have hF' : e' (ι F) = e (ι F) * twistFactor t m' := by
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hmono]
    by_cases hdm : (fun i => (d i : ℤ)) = m'
    · rw [hdm]
    · rw [hc0 d hd hdm, map_zero, map_zero, map_zero, zero_mul, zero_mul]
  have hDt : e' (ι D) = e (ι D) * twistFactor t one := by
    simp only [hDdef, LaurentSubalgebraEvaluation.constMulProdX, map_mul, map_prod, hA, hvt, Finset.prod_mul_distrib, twistFactor, hone, zpow_one]; ring
  have heD : e (ι D) ≠ 0 := by
    simp only [hDdef, LaurentSubalgebraEvaluation.constMulProdX, map_mul, map_prod]
    exact mul_ne_zero hπ (Finset.prod_ne_zero_iff.2 fun i _ => hv0 i)
  have h1 : e' x * e' (ι D) ^ M = e x * e (ι D) ^ M * twistFactor t m' := by
    rw [← map_pow, ← map_mul, hxD, hF', ← hxD, map_mul, map_pow]
  rw [hDt, hm', twistFactor_add ht, twistFactor_nsmul, twistFactor_add ht, twistFactor_zero, one_mul] at h1
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero M heD) (pow_ne_zero M (twistFactor_ne_zero ht one))) ?_
  rw [← mul_pow]; rw [mul_pow] at h1; rw [mul_pow, h1]; ring
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation
