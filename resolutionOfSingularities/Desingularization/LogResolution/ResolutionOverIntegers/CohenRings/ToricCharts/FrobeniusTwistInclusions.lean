import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatFiniteBijective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PBasisOfRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FrobeniusTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [Fact p.Prime]

theorem add_pow_char_of_natCast_eq_zero {R : Type*} [CommRing R] (hp0 : (p : R) = 0) (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · haveI : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
    exact add_pow_char (R := R) (p := p) x y

section
variable {A : Type*} {C : Type u} [CommRing A] [CommRing C] [Algebra A C] [CharP A p] [CharP C p]

noncomputable abbrev frobeniusTwistIncludeLeft (A : Type*) (C : Type u) [CommRing A] [CommRing C] [Algebra A C] [CharP A p] :
    C →+* TensorProduct A C (FrobeniusTwist p A) :=
  Algebra.TensorProduct.includeLeftRingHom

noncomputable abbrev frobeniusTwistIncludeRight (A : Type*) (C : Type u) [CommRing A] [CommRing C] [Algebra A C] [CharP A p] :
    A →+* TensorProduct A C (FrobeniusTwist p A) :=
  (Algebra.TensorProduct.includeRight : FrobeniusTwist p A →ₐ[A] TensorProduct A C (FrobeniusTwist p A)).toRingHom

def toFrobeniusTwist (p : ℕ) {A : Type*} (a : A) : FrobeniusTwist p A := a

def ofFrobeniusTwist (p : ℕ) {A : Type*} (a : FrobeniusTwist p A) : A := a

theorem frobeniusTwistIncludeLeft_apply (c : C) : frobeniusTwistIncludeLeft (p := p) A C c = c ⊗ₜ[A] (1 : FrobeniusTwist p A) := rfl
theorem frobeniusTwistIncludeRight_apply (a : A) : frobeniusTwistIncludeRight (p := p) A C a = (1 : C) ⊗ₜ[A] toFrobeniusTwist p a := rfl

theorem relativeFrobenius_frobeniusTwistIncludeLeft (c : C) : relativeFrobenius (p := p) A C (frobeniusTwistIncludeLeft (p := p) A C c) = c ^ p := by
  rw [frobeniusTwistIncludeLeft_apply, relativeFrobenius_tmul]
  have : algebraMap A C (1 : A) = 1 := map_one _
  exact (congrArg (c ^ p * ·) this).trans (mul_one _)

theorem relativeFrobenius_frobeniusTwistIncludeRight (a : A) : relativeFrobenius (p := p) A C (frobeniusTwistIncludeRight (p := p) A C a) = algebraMap A C a := by
  rw [frobeniusTwistIncludeRight_apply, relativeFrobenius_tmul, one_pow, one_mul]
  rfl

theorem frobeniusTwistIncludeLeft_algebraMap (a : A) : frobeniusTwistIncludeLeft (p := p) A C (algebraMap A C a) = frobeniusTwistIncludeRight (p := p) A C (a ^ p) := by
  rw [frobeniusTwistIncludeLeft_apply, frobeniusTwistIncludeRight_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

theorem frobeniusTwistIncludeLeft_mul_frobeniusTwistIncludeRight (c : C) (a : A) : frobeniusTwistIncludeLeft (p := p) A C c * frobeniusTwistIncludeRight (p := p) A C a = c ⊗ₜ[A] toFrobeniusTwist p a := by
  rw [frobeniusTwistIncludeLeft_apply, frobeniusTwistIncludeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem tmul_eq_frobeniusTwistIncludeLeft_mul (c : C) (a : FrobeniusTwist p A) :
    c ⊗ₜ[A] a = frobeniusTwistIncludeLeft (p := p) A C c * frobeniusTwistIncludeRight (p := p) A C (ofFrobeniusTwist p a) :=
  (frobeniusTwistIncludeLeft_mul_frobeniusTwistIncludeRight c (ofFrobeniusTwist p a)).symm

theorem pow_eq_frobeniusTwistIncludeLeft_relativeFrobenius (x : TensorProduct A C (FrobeniusTwist p A)) :
    x ^ p = frobeniusTwistIncludeLeft (p := p) A C (relativeFrobenius (p := p) A C x) := by
  have hp0 : ((p : ℕ) : TensorProduct A C (FrobeniusTwist p A)) = 0 := by
    rw [← map_natCast (frobeniusTwistIncludeLeft (p := p) A C) p, CharP.cast_eq_zero, map_zero]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  | tmul c a =>
    rw [tmul_eq_frobeniusTwistIncludeLeft_mul, mul_pow, map_mul, relativeFrobenius_frobeniusTwistIncludeLeft, relativeFrobenius_frobeniusTwistIncludeRight, map_mul, map_pow, frobeniusTwistIncludeLeft_algebraMap, map_pow]
  | add x y hx hy => rw [add_pow_char_of_natCast_eq_zero hp0, hx, hy, map_add, map_add]

theorem exists_sub_sum_frobeniusTwistIncludeLeft_mul_mem {ι : Type*} [Fintype ι] (P : Ideal A) (e : ι → A)
    (hA : ∀ a : A, ∃ g : ι → A, a - ∑ i, g i ^ p * e i ∈ P) (x : TensorProduct A C (FrobeniusTwist p A)) :
    ∃ c : ι → C, x - ∑ i, frobeniusTwistIncludeLeft (p := p) A C (c i) * frobeniusTwistIncludeRight (p := p) A C (e i) ∈ P.map (frobeniusTwistIncludeRight (p := p) A C) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c0 a =>
    obtain ⟨g, hg⟩ := hA (ofFrobeniusTwist p a)
    refine ⟨fun i => c0 * algebraMap A C (g i), ?_⟩
    have h := (P.map (frobeniusTwistIncludeRight (p := p) A C)).mul_mem_left (frobeniusTwistIncludeLeft (p := p) A C c0) (Ideal.mem_map_of_mem _ hg)
    convert h using 1
    rw [tmul_eq_frobeniusTwistIncludeLeft_mul, map_sub, map_sum, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, frobeniusTwistIncludeLeft_algebraMap (p := p) (A := A) (C := C)]
    ring
  | add x y hx hy =>
    obtain ⟨c1, h1⟩ := hx
    obtain ⟨c2, h2⟩ := hy
    refine ⟨c1 + c2, ?_⟩
    convert add_mem h1 h2 using 1
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring

end

section
open MvPolynomial

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c' c'' : ℕ}

noncomputable def lastVariablesHom (p : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (c' c'' : ℕ) :
    MvPolynomial (Fin c'') (ZMod p) →+* ToricPolynomialRing (ZMod p) Q (c' + c'') :=
  eval₂Hom (C.comp (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) Q))) (fun j => X (Fin.natAdd c' j))

noncomputable def lastVariablesMonomial (p : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (c' c'' : ℕ) (α : Fin c'' → Fin p) :
    ToricPolynomialRing (ZMod p) Q (c' + c'') :=
  NilpotentLifting.monomial (fun j => (X (Fin.natAdd c' j) : ToricPolynomialRing (ZMod p) Q (c' + c''))) α

theorem lastVariablesHom_X (j : Fin c'') : lastVariablesHom p Q c' c'' (X j) = X (Fin.natAdd c' j) := by
  simp [lastVariablesHom]

theorem lastVariablesHom_C (s : ZMod p) : lastVariablesHom p Q c' c'' (C s) = C (AddMonoidAlgebra.single 0 s) := by
  simp [lastVariablesHom]

theorem exists_sub_lastVariablesHom_mem (P : Ideal (ToricPolynomialRing (ZMod p) Q (c' + c'')))
    (hq : ∀ q : Q, q ≠ 0 → (C (AddMonoidAlgebra.single q 1) : ToricPolynomialRing (ZMod p) Q (c' + c'')) ∈ P)
    (hx : ∀ i : Fin c', (X (Fin.castAdd c'' i) : ToricPolynomialRing (ZMod p) Q (c' + c'')) ∈ P)
    (a : ToricPolynomialRing (ZMod p) Q (c' + c'')) : ∃ f, a - lastVariablesHom p Q c' c'' f ∈ P := by
  induction a using MvPolynomial.induction_on with
  | C b =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add b1 b2 h1 h2 =>
      obtain ⟨f1, h1⟩ := h1
      obtain ⟨f2, h2⟩ := h2
      refine ⟨f1 + f2, ?_⟩
      convert add_mem h1 h2 using 1
      rw [C_add, map_add]; ring
    | single q s =>
      by_cases hq0 : q = 0
      · subst hq0
        refine ⟨C s, ?_⟩
        rw [lastVariablesHom_C, sub_self]; exact zero_mem _
      · refine ⟨0, ?_⟩
        have e : (C (AddMonoidAlgebra.single q s) : ToricPolynomialRing (ZMod p) Q (c' + c'')) =
            C (AddMonoidAlgebra.single 0 s) * C (AddMonoidAlgebra.single q 1) := by
          rw [← C_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [map_zero, sub_zero, e]
        exact P.mul_mem_left _ (hq q hq0)
  | add a b ha hb =>
    obtain ⟨f1, h1⟩ := ha
    obtain ⟨f2, h2⟩ := hb
    refine ⟨f1 + f2, ?_⟩
    convert add_mem h1 h2 using 1
    rw [map_add]; ring
  | mul_X a i ha =>
    obtain ⟨f, hf⟩ := ha
    induction i using Fin.addCases with
    | left j =>
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact P.mul_mem_left _ (hx j)
    | right j =>
      refine ⟨f * X j, ?_⟩
      rw [map_mul, lastVariablesHom_X, ← sub_mul]
      exact P.mul_mem_right _ hf

theorem exists_sub_sum_pow_mul_lastVariablesMonomial_mem (P : Ideal (ToricPolynomialRing (ZMod p) Q (c' + c'')))
    (hq : ∀ q : Q, q ≠ 0 → (C (AddMonoidAlgebra.single q 1) : ToricPolynomialRing (ZMod p) Q (c' + c'')) ∈ P)
    (hx : ∀ i : Fin c', (X (Fin.castAdd c'' i) : ToricPolynomialRing (ZMod p) Q (c' + c'')) ∈ P)
    (a : ToricPolynomialRing (ZMod p) Q (c' + c'')) :
    ∃ g : (Fin c'' → Fin p) → ToricPolynomialRing (ZMod p) Q (c' + c''), a - ∑ α, g α ^ p * lastVariablesMonomial p Q c' c'' α ∈ P := by
  obtain ⟨f, hf⟩ := exists_sub_lastVariablesHom_mem P hq hx a
  have ht : IsPBasisOfRing p (Fin.elim0 : Fin 0 → ZMod p) := ToricPBasis.isPBasisOfRing_fin_zero_of_pow_eq_self (fun x => ZMod.pow_card x) _
  obtain ⟨c, hc⟩ := PBasisPair.exists_mvPolynomial_eq_sum_pow_mul_monomial (p := p) (N := c'') ht f
  refine ⟨fun α => lastVariablesHom p Q c' c'' (c (default, α)), ?_⟩
  have key : lastVariablesHom p Q c' c'' f = ∑ α, (lastVariablesHom p Q c' c'' (c (default, α))) ^ p * lastVariablesMonomial p Q c' c'' α := by
    conv_lhs => rw [hc, map_sum, Fintype.sum_prod_type, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [lastVariablesMonomial, NilpotentLifting.monomial, map_prod, map_pow, lastVariablesHom_X]
    congr!
  rw [← key]
  exact hf

theorem toricPolynomialLift_C_single {B : Type u} [CommRing B] [CharP B p] (χ : Multiplicative Q →* B) {c : ℕ} (y : Fin c → B) (q : Q) :
    toricPolynomialLift (p := p) χ y (C (AddMonoidAlgebra.single q 1)) = χ (Multiplicative.ofAdd q) := by
  simp [toricPolynomialLift, monoidAlgebraLift, AddMonoidAlgebra.liftNCRingHom_single]

theorem toricPolynomialLift_X {B : Type u} [CommRing B] [CharP B p] (χ : Multiplicative Q →* B) {c : ℕ} (y : Fin c → B) (i : Fin c) :
    toricPolynomialLift (p := p) χ y (X i) = y i := by
  simp [toricPolynomialLift]

theorem finite_frobeniusTwist_toricPolynomialRing (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (hQ : IsToric Q) [CharP (ToricPolynomialRing (ZMod p) Q c) p] :
    Module.Finite (ToricPolynomialRing (ZMod p) Q c) (FrobeniusTwist p (ToricPolynomialRing (ZMod p) Q c)) := by
  have h : (frobenius (ToricPolynomialRing (ZMod p) Q c) p).Finite := by
    rw [RingHom.finite_iff_isIntegral_and_finiteType]
    refine ⟨fun x => ?_, ToricRelativeFrobenius.frobenius_toricPolynomialRing_finiteType Q c hQ⟩
    refine ⟨Polynomial.X ^ p - Polynomial.C x, Polynomial.monic_X_pow_sub_C x (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [Polynomial.eval₂_sub, frobenius_def]
  exact h

end

end FrobeniusTwist
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
