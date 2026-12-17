import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOfMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.UnitFaces
open scoped BigOperators
section
universe u

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents (A : Subalgebra k K) (P : Ideal A) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_eq_monomialUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.monomialUnit_zero, Units.val_one]

section
variable (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime]
include T

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt {q : Fin r → ℤ} (hq : q ∈ Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_mem T (algebraMap _ T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q T.c ⟨q, hq⟩))
  rw [T.σmono] at h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents_isFace : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.IsFace Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e) := by
  refine ⟨fun q h => h.1, ⟨Q.zero_mem, ?_⟩, fun x hx y hy => ⟨Q.add_mem hx.1 hy.1, ?_⟩, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_zero]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_add]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ hx.2 hy.2
  · intro x hx y hy h
    refine ⟨hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_left_of_mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt T P hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt T P hy) ?_⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_add]
    exact h.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitFace_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e :=
  Set.ext fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.mem_nonUnitExponents_iff (a : Fin r → ℤ) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) ↔ a ∈ Q ∧ a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, fun h => h2 h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_mem_localizationAt T P h1, fun h => h2 ⟨h1, h⟩⟩

section
variable {r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (s : (Fin r' → ℤ) →+ (Fin r → ℤ))
  (hs : ∀ x, φ (s x) = x) (hker : ∀ x, φ x = 0 ↔ ∃ f₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e, ∃ f₂ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e, x = f₁ - f₂)
include hker

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_unitMonomial_of_eq_zero {x : Fin r → ℤ} (hx : φ x = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e x) := by
  obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := (hker x).1 hx
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (f₁ - f₂) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e f₁ * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e f₂)⁻¹ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_eq_monomialUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_eq_monomialUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_eq_monomialUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.monomialUnit_sub, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [h]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_mul _ h₁.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_inv _ h₂.2)

include hs in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.exists_unit_pulledMonomials_eq {q : Fin r → ℤ} :
    ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) u ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.pulledMonomials e s) (φ q) = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (s (φ q) - q), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnitIn_unitMonomial_of_eq_zero T P φ hker (by rw [map_sub, hs, sub_self]), ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_pulledMonomials, mul_comm, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitMonomial_add]
  congr 1
  abel

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.eq_zero_iff_mem_unitExponents {q : Fin r → ℤ} (hq : q ∈ Q) : φ q = 0 ↔ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents A P Q e := by
  constructor
  · intro h
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := (hker q).1 h
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents_isFace T P).face q hq f₂ h₂.1 (by rw [he, sub_add_cancel]; exact h₁)
  · intro h
    exact (hker q).2 ⟨q, h, 0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.unitExponents_isFace T P).zero, by simp⟩
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.algebraMap_mem_monomialIdeal (E : Set (Fin r → ℤ)) (x : T.S) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q T.S E) :
    algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) E := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal at *
  have h := Ideal.mem_map_of_mem (algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P))) hx
  rw [Ideal.map_span] at h
  refine (Ideal.span_le.2 ?_) h
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨q, hq, by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationAt]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.const_localizationAt (a : k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) a = algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q T.S a) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMap_localizationAt T P _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.boundaryIdeal : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) :=
  Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (p : k)} ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.chartEquation_mem_boundaryIdeal (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q T.c (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.boundaryIdeal T P := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.algebraMap_mem_monomialIdeal T P _ _ hE.sub_const_mem_monomialIdeal
  rw [map_sub, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.const_localizationAt] at h
  have heq : algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) =
      (algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) - _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (p : k)) +
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (p : k) := by
    ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mem_sup_right h) (Ideal.mem_sup_left (Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.isUnit_quotient_mk_iff (hle : Ideal.span {algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)} ≤ IsLocalRing.maximalIdeal _)
    (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)}) x) ↔
      x ∉ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) := by
  constructor
  · rintro ⟨w, hw⟩ hx
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((w⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T))ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T))
    have h1 : Ideal.Quotient.mk (Ideal.span {algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)}) (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← hw, Units.mul_inv, map_one, sub_self]
    have h2 := hle (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have h3 : x * y ∈ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) := Ideal.mul_mem_right _ _ hx
    have h4 : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) ∈ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) := by
      have h5 := Ideal.sub_mem _ h3 h2
      rwa [sub_sub_cancel] at h5
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h4)
  · intro hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
    exact hx.map _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit.UnitFaces
