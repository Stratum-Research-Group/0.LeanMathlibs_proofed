import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.HomogeneousNumerators
namespace Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
universe u

section

open MvPolynomial
open scoped nonZeroDivisors

section

variable {A : Type u} [CommRing A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.constant_mem_nonZeroDivisors {e : A} (he : e ∈ A⁰) : (C e : MvPolynomial (Fin r) A) ∈ (MvPolynomial (Fin r) A)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun p hp => ?_
  ext v
  have h := congrArg (coeff v) hp
  rw [mul_comm, coeff_C_mul, coeff_zero_apply] at h
  rw [coeff_zero_apply]
  exact mem_nonZeroDivisors_iff_right.mp he _ (by rw [mul_comm]; exact h)

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.isUnit_algebraMap_constant {e : A} (he : e ∈ A⁰) :
    IsUnit (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e)) :=
  IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (⟨C e, _root_.Desingularization.FunctorialResolution.KaehlerRank.constant_mem_nonZeroDivisors he⟩ : (MvPolynomial (Fin r) A)⁰)

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.smul_eq_constant_mul (a : A) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : a • x = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C a) * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), MvPolynomial.algebraMap_eq]

def _root_.Desingularization.FunctorialResolution.KaehlerRank.monomialMultiples (A : Type u) [CommRing A] (r : ℕ) (a : Fin r →₀ ℕ) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) where
  carrier := {y | ∃ e ∈ A⁰, ∃ c : A, algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * y =
    algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (monomial a c)}
  zero_mem' := ⟨1, one_mem _, 0, by rw [mul_zero, map_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨e₁, he₁, c₁, h₁⟩ ⟨e₂, he₂, c₂, h₂⟩
    refine ⟨e₁ * e₂, mul_mem he₁ he₂, e₂ * c₁ + e₁ * c₂, ?_⟩
    calc algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (e₁ * e₂)) * (x + y)
        = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₂) *
            (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₁) * x) +
          algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₁) *
            (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₂) * y) := by rw [C_mul, map_mul]; ring
      _ = _ := by rw [h₁, h₂, ← map_mul, ← map_mul, ← map_add, C_mul_monomial, C_mul_monomial, ← map_add (monomial a)]
  smul_mem' := by
    rintro b x ⟨e, he, c, h⟩
    refine ⟨e, he, b * c, ?_⟩
    show _ * (b • x) = _
    rw [_root_.Desingularization.FunctorialResolution.KaehlerRank.smul_eq_constant_mul, mul_left_comm, h, ← map_mul, C_mul_monomial]

def _root_.Desingularization.FunctorialResolution.KaehlerRank.offWeightSubmodule (A : Type u) [CommRing A] (r : ℕ) (a : Fin r →₀ ℕ) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) where
  carrier := {y | ∃ e ∈ A⁰, ∃ q : MvPolynomial (Fin r) A, coeff a q = 0 ∧
    algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * y = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) q}
  zero_mem' := ⟨1, one_mem _, 0, coeff_zero_apply a, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨e₁, he₁, q₁, hq₁, h₁⟩ ⟨e₂, he₂, q₂, hq₂, h₂⟩
    refine ⟨e₁ * e₂, mul_mem he₁ he₂, C e₂ * q₁ + C e₁ * q₂, ?_, ?_⟩
    · rw [coeff_add_apply, coeff_C_mul, coeff_C_mul, hq₁, hq₂, mul_zero, mul_zero, add_zero]
    calc algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (e₁ * e₂)) * (x + y)
        = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₂) *
            (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₁) * x) +
          algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₁) *
            (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e₂) * y) := by rw [C_mul, map_mul]; ring
      _ = _ := by rw [h₁, h₂, ← map_mul, ← map_mul, ← map_add]
  smul_mem' := by
    rintro b x ⟨e, he, q, hq, h⟩
    refine ⟨e, he, C b * q, by rw [coeff_C_mul, hq, mul_zero], ?_⟩
    show _ * (b • x) = _
    rw [_root_.Desingularization.FunctorialResolution.KaehlerRank.smul_eq_constant_mul, mul_left_comm, h, ← map_mul]

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_monomialMultiples (a : Fin r →₀ ℕ) : _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a ≤ _root_.Desingularization.FunctorialResolution.KaehlerRank.monomialMultiples A r a :=
  Submodule.span_le.mpr fun _ hy => hy

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial {a : Fin r →₀ ℕ} {e c : A} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (he : e ∈ A⁰)
    (h : algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x =
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (monomial a c)) : x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a :=
  Submodule.subset_span ⟨e, he, c, h⟩

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_offWeightSubmodule {a b : Fin r →₀ ℕ} (hb : b ≠ a) : _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r b ≤ _root_.Desingularization.FunctorialResolution.KaehlerRank.offWeightSubmodule A r a := by
  refine Submodule.span_le.mpr fun y hy => ?_
  refine hy.elim fun e he => he.2.elim fun c hc => ⟨e, he.1, monomial b c, ?_, hc⟩
  rw [coeff_monomial, if_neg hb]

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_iSupIndep : iSupIndep (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r) := by
  rw [iSupIndep_def]
  intro a
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (b) (_ : b ≠ a), _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r b) ≤ _root_.Desingularization.FunctorialResolution.KaehlerRank.offWeightSubmodule A r a := iSup₂_le fun b hb => _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_offWeightSubmodule hb
  have h2 : x ∈ _root_.Desingularization.FunctorialResolution.KaehlerRank.offWeightSubmodule A r a := hle hx'
  refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_monomialMultiples a hx).elim fun e he => he.2.elim fun c hc => ?_
  refine h2.elim fun e' he' => he'.2.elim fun q hq => ?_
  have key : C e' * monomial a c = C e * q := IsFractionRing.injective (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (by
    rw [map_mul, map_mul, ← hc, ← hq.2]; ring)
  have hc0 : c = 0 := by
    have h := congrArg (coeff a) key
    rw [coeff_C_mul, coeff_C_mul, coeff_monomial, if_pos rfl, hq.1, mul_zero, mul_comm] at h
    exact mem_nonZeroDivisors_iff_right.mp he'.1 _ h
  rw [hc0, map_zero, map_zero] at hc
  exact (_root_.Desingularization.FunctorialResolution.KaehlerRank.isUnit_algebraMap_constant he.1).mul_right_eq_zero.mp hc

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_mul_mem {a b : Fin r →₀ ℕ} {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r b) :
    x * y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (a + b) := by
  refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_monomialMultiples a hx).elim fun e he => he.2.elim fun c hc => ?_
  refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_monomialMultiples b hy).elim fun e' he' => he'.2.elim fun c' hc' => ?_
  refine _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial (e := e * e') (c := c * c') (mul_mem he.1 he'.1) ?_
  calc algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C (e * e')) * (x * y)
      = (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x) *
          (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e') * y) := by rw [C_mul, map_mul]; ring
    _ = _ := by rw [hc, hc', ← map_mul, monomial_mul]

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.weight_submodules_split : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataSplitsByWeight.{u} := by
  intro k _ _ A _ _ _ _ r 𝔞 𝔟 IS 𝔡 d Q hQ
  refine ⟨⟨_root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_iSupIndep, fun ν x hx => ?_⟩, _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial (e := 1) (c := 1) (one_mem _) (by rw [monomial_zero', mul_one]),
    fun a b x y hx hy => _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_mul_mem hx hy⟩
  classical
  have hg := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_homogeneous_numerator k A (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d Q hQ ν x hx
  refine hg.elim fun e he => he.elim fun p hp => ?_
  let y : (Fin r →₀ ℕ) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun a => if h : a ∈ p.support then Classical.choose (hp.2.2 a h) else 0
  have hy : ∀ a ∈ p.support, y a ∈ Q.piece ν ∧ algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * y a =
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (monomial a (p.coeff a)) := fun a h => by
    simp only [y, dif_pos h]; exact Classical.choose_spec (hp.2.2 a h)
  refine ⟨p.support, y, fun a h => ⟨(hy a h).1, _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial hp.1 (hy a h).2⟩, ?_⟩
  refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.isUnit_algebraMap_constant hp.1).mul_left_cancel ?_
  calc algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * x
      = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p := hp.2.1
    _ = algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (∑ a ∈ p.support, monomial a (p.coeff a)) :=
        congrArg _ p.as_sum
    _ = ∑ a ∈ p.support, algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (C e) * y a := by
        rw [map_sum]; exact Finset.sum_congr rfl fun a h => ((hy a h).2).symm
    _ = _ := (Finset.mul_sum _ _ _).symm

end

end Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
