import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLiftSupplement
open scoped BigOperators
section
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_quotientLift_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o) ↔ IsUnit o := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨o', ho'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hinv
    refine IsUnit.of_mul_eq_one o' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P ?_)
    rw [map_mul, ho', map_one, mul_inv_cancel₀ h0]
  · rintro ⟨w, rfl⟩
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P ((w⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T))ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P _, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationAt (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (x : AddMonoidAlgebra k Q) :
    algebraMap (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) x =
      algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (algebraMap (AddMonoidAlgebra k Q) T.S x) :=
  IsScalarTower.algebraMap_apply (AddMonoidAlgebra k Q) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationQuotient (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (x : AddMonoidAlgebra k Q) :
    algebraMap (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) x =
      Ideal.Quotient.mk _ (algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (algebraMap (AddMonoidAlgebra k Q) T.S x)) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationAt, Ideal.Quotient.mk_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mk_algebraMap]
  exact T.σmono q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomialOrZero (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] {a : Fin r → ℤ} (ha : a ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialOrZero k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialOrZero
  rw [dif_pos ha]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial T P ⟨a, ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_span_quotientLift_eq_of_mem_spanIn (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (X : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)))
    (y : K) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P '' X)) : ∃ o ∈ Ideal.span X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o = y := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, SetLike.mem_coe] at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, Ideal.subset_span hx, rfl⟩
  | zero => exact ⟨0, Ideal.zero_mem _, map_zero _⟩
  | add y y' _ _ h1 h2 =>
      obtain ⟨o1, m1, rfl⟩ := h1
      obtain ⟨o2, m2, rfl⟩ := h2
      exact ⟨o1 + o2, Ideal.add_mem _ m1 m2, map_add _ _ _⟩
  | smul a y _ h1 =>
      obtain ⟨o1, m1, rfl⟩ := h1
      obtain ⟨a', ha'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P a.2
      refine ⟨a' * o1, Ideal.mul_mem_left _ _ m1, ?_⟩
      rw [map_mul, ha']
      rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_span_iff_quotientLift_mem_spanIn (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (X : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)))
    (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) : o ∈ Ideal.span X ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P '' X) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, SetLike.mem_coe]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
        rw [smul_eq_mul, map_mul]
        have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P x = (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P a, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P a⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) • _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P x := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
  · intro h
    obtain ⟨o', ho', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_span_quotientLift_eq_of_mem_spanIn T P X _ h
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P he] at ho'

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLiftSupplement
