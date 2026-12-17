import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
universe u

section

open Polynomial

variable {K : Type u} [Field K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent (r : ℕ) : (Fin r →₀ ℕ) →+ (Fin r → ℤ) where
  toFun m := fun D => -((m D : ℕ) : ℤ)
  map_zero' := by funext D; simp
  map_add' a b := by funext D; simp; ring

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent (K : Type u) [Field K] (r : ℕ) : MvPolynomial (Fin r) K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  AddMonoidAlgebra.mapDomainRingHom K (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial (m : Fin r →₀ ℕ) (c : K) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent K r (MvPolynomial.monomial m c) = AddMonoidAlgebra.single (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r m) c := by
  exact AddMonoidAlgebra.mapDomain_single

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial (K : Type u) [Field K] (r : ℕ) (N : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (fun _ => -(N : ℤ)) 1

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial (K : Type u) [Field K] (r : ℕ) (N : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial_mul_inverseDiagonalMonomial (N : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial K r N * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial K r N = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  funext D
  try simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial_mem_range (N : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial K r N ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent K r).range := by
  refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => N) 1, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial]
  congr 1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.exists_mul_inverseDiagonalMonomial_mem_range (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : ∃ N : ℕ, ∀ M, N ≤ M → x * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial K r M ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent K r).range := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun M _ => by rw [zero_mul]; exact zero_mem _⟩
  | add f g hf hg =>
    refine hf.elim fun N1 h1 => hg.elim fun N2 h2 => ⟨max N1 N2, fun M hM => ?_⟩
    rw [add_mul]
    exact add_mem (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM))
  | single n c =>
    refine ⟨Finset.univ.sup fun D => (n D).toNat, fun M hM => ?_⟩
    refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun D => (M - n D).toNat) c, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext D
    have h := Finset.le_sup (f := fun D => (n D).toNat) (Finset.mem_univ D)
    simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent]
    omega

variable {A : Type u} [CommRing A] [IsDomain A]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding (ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : MvPolynomial (Fin r) (FractionRing A) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  ι.comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent (FractionRing A) r)

section

variable (ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
  (hC : ∀ a : A, ι (AddMonoidAlgebra.single 0 (algebraMap A _ a)) =
    algebraMap (MvPolynomial (Fin r) A) _ (MvPolynomial.C a))
  (hU : ∀ D, ι (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D = 1)
include hC hU

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_single_neg (D : Fin r) : ι (AddMonoidAlgebra.single (-(Pi.single D 1 : Fin r → ℤ)) 1) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
  have h1 : (AddMonoidAlgebra.single (-(Pi.single D 1 : Fin r → ℤ)) 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = 1 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]
  calc ι (AddMonoidAlgebra.single (-(Pi.single D 1 : Fin r → ℤ)) 1)
      = ι (AddMonoidAlgebra.single (-(Pi.single D 1 : Fin r → ℤ)) 1) * (ι (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) := by rw [hU D, mul_one]
    _ = ι (AddMonoidAlgebra.single (-(Pi.single D 1 : Fin r → ℤ)) 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by rw [map_mul, mul_assoc]
    _ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by rw [h1, map_one, one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding_comp_map : (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι).comp (MvPolynomial.map (algebraMap A (FractionRing A))) =
    algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun D => ?_)
  · rw [RingHom.comp_apply, MvPolynomial.map_C, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding, RingHom.comp_apply, MvPolynomial.C_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial, map_zero]
    exact hC a
  · rw [RingHom.comp_apply, MvPolynomial.map_X, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding, RingHom.comp_apply, MvPolynomial.X, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial]
    have he : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r (Finsupp.single D 1) = -(Pi.single D 1 : Fin r → ℤ) := by
      funext D'
      by_cases h : D' = D
      · subst h; simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent]
      · simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent, h]
    rw [he]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_single_neg ι hC hU D

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.isFractionRing_polynomialEmbedding : @IsFractionRing (MvPolynomial (Fin r) (FractionRing A)) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι).toAlgebra := by
  letI : Algebra (MvPolynomial (Fin r) (FractionRing A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι).toAlgebra
  letI : Algebra (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) (FractionRing A)) :=
    MvPolynomial.algebraMvPolynomial
  haveI : IsScalarTower (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) (FractionRing A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [MvPolynomial.algebraMap_def]
      exact (RingHom.congr_fun (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding_comp_map ι hC hU) x).symm
  haveI : IsLocalization ((nonZeroDivisors A).map (MvPolynomial.C (σ := Fin r)))
      (MvPolynomial (Fin r) (FractionRing A)) := MvPolynomial.isLocalization _ _
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    ((nonZeroDivisors A).map (MvPolynomial.C (σ := Fin r))) _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := by
  letI : Algebra (MvPolynomial (Fin r) (FractionRing A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.isFractionRing_polynomialEmbedding ι hC hU
  exact IsFractionRing.injective (MvPolynomial (Fin r) (FractionRing A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective : Function.Injective ι := by
  refine (injective_iff_map_eq_zero ι).2 fun x hx => ?_
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.exists_mul_inverseDiagonalMonomial_mem_range x).elim fun N hN => ?_
  refine (RingHom.mem_range.1 (hN N le_rfl)).elim fun p hp => ?_
  have hp0 : p = 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding_injective ι hC hU (by
    show ι (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent _ r p) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι 0
    rw [hp, map_mul, hx, zero_mul, map_zero])
  calc x = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial _ r N * (x * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial _ r N) := by rw [mul_comm x, ← mul_assoc, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial_mul_inverseDiagonalMonomial, one_mul]
    _ = 0 := by rw [← hp, hp0, map_zero, mul_zero]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
