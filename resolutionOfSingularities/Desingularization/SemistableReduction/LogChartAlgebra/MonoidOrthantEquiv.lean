import Desingularization.SemistableReduction.LogChartAlgebra.MonomialUnit
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace MonomialUnits
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hMonomialUnitExponentZero : MonomialUnitExponentZero k) {R : Subalgebra k K} (hR : IsPoint R)
  {T : Set K} (hT : T ⊆ R)
include hMonomialUnitExponentZero hR

theorem eq_of_isUnit_div_laurentMonomial (D : Desingularization.LogRegularModels.LogCoordinates R T) {b b' : Fin D.r → ℤ} (h : Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial D.e b / laurentMonomial D.e b')) : b = b' :=
  sub_eq_zero.1 (hMonomialUnitExponentZero K (fun _ => T) R hR D _ (by rwa [laurentMonomial_sub]))

include hMonomialDivisorUnit hMonoidMonomialsAreMonomial hT

theorem exists_isUnit_div_laurentMonomial (C C' : Desingularization.LogRegularModels.LogCoordinates R T) (c : Fin C.r → ℤ) : ∃ b, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e b) := by
  have hc : c ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := C.gen ▸ AddSubgroup.mem_top c
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨hM, -⟩ := hMonoidMonomialsAreMonomial K (fun _ => T) R hR hT C x hx
    obtain ⟨b, -, hu⟩ := hMonomialDivisorUnit K (fun _ => T) R hR C' _ hM
    exact ⟨b, hu⟩
  | zero => exact ⟨0, by rw [ConeMonomials.laurentMonomial_zero, ConeMonomials.laurentMonomial_zero, div_one]; exact ConeMonomials.isU_one R⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, h1⟩ := hx
    obtain ⟨b2, h2⟩ := hy
    exact ⟨b1 + b2, by rw [ConeMonomials.laurentMonomial_add, ConeMonomials.laurentMonomial_add]; exact isUnit_mul_div_mul h1 h2⟩
  | neg x _ hx =>
    obtain ⟨b, h⟩ := hx
    exact ⟨-b, by rw [laurentMonomial_neg, laurentMonomial_neg, inv_div_inv]; exact isUnit_div_swap h⟩

theorem exists_addMonoidHom_isUnit_div_laurentMonomial (C C' : Desingularization.LogRegularModels.LogCoordinates R T) :
    ∃ g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ), ∀ c, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c)) := by
  choose g hg using exists_isUnit_div_laurentMonomial hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT C C'
  refine ⟨AddMonoidHom.mk' g fun c1 c2 => ?_, fun c => hg c⟩
  apply eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hR C'
  have h1 := isUnit_div_swap (hg (c1 + c2))
  have h2 := isUnit_mul_div_mul (hg c1) (hg c2)
  rw [← ConeMonomials.laurentMonomial_add, ← ConeMonomials.laurentMonomial_add] at h2
  exact isUnit_div_trans (ConeMonomials.laurentMonomial_ne_zero _ _) h1 h2

theorem map_mem_monoid_of_isUnit_div (C C' : Desingularization.LogRegularModels.LogCoordinates R T) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ))
    (hg : ∀ c, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c))) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : g a ∈ C'.Q := by
  obtain ⟨hM, -⟩ := hMonoidMonomialsAreMonomial K (fun _ => T) R hR hT C a ha
  obtain ⟨b, hb, hu⟩ := hMonomialDivisorUnit K (fun _ => T) R hR C' _ hM
  have : g a = b := eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hR C' (isUnit_div_trans (ConeMonomials.laurentMonomial_ne_zero _ _) (isUnit_div_swap (hg a)) hu)
  rw [this]; exact hb

theorem exists_addEquiv_mem_monoid_iff (C C' : Desingularization.LogRegularModels.LogCoordinates R T) :
    ∃ φ : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ), ∀ a, a ∈ C.Q ↔ φ a ∈ C'.Q := by
  obtain ⟨g, hg⟩ := exists_addMonoidHom_isUnit_div_laurentMonomial hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT C C'
  obtain ⟨h, hh⟩ := exists_addMonoidHom_isUnit_div_laurentMonomial hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT C' C
  have hgh : ∀ c, h (g c) = c := fun c =>
    (eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hR C (isUnit_div_trans (ConeMonomials.laurentMonomial_ne_zero _ _) (hg c) (hh (g c)))).symm
  have hhg : ∀ b, g (h b) = b := fun b =>
    (eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hR C' (isUnit_div_trans (ConeMonomials.laurentMonomial_ne_zero _ _) (hh b) (hg (h b)))).symm
  refine ⟨{ toFun := g, invFun := h, left_inv := hgh, right_inv := hhg, map_add' := g.map_add }, fun a => ?_⟩
  show a ∈ C.Q ↔ g a ∈ C'.Q
  refine ⟨map_mem_monoid_of_isUnit_div hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT C C' g hg, fun ha => ?_⟩
  have := map_mem_monoid_of_isUnit_div hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT C' C h hh ha
  rwa [hgh] at this

end

theorem exists_addEquiv_monoid_eq_orthant (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hMonomialUnitExponentZero : MonomialUnitExponentZero k) {R : Subalgebra k K} (hR : IsPoint R)
    {S : Set K} (C C' : Desingularization.LogRegularModels.LogCoordinates R S) (hC' : ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i := by
  obtain ⟨a₀, ha₀, -, hr⟩ := C.bdry
  have hT : ({laurentMonomial C.e a₀} : Set K) ⊆ R := by
    rintro x rfl; exact ConeMonomials.laurentMonomial_mem_of_mem_cone C ha₀
  obtain ⟨φ, hφ⟩ := exists_addEquiv_mem_monoid_iff hMonomialDivisorUnit hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hR hT (changeBoundary C hr) (changeBoundary C' hr)
  have hrr : C'.r = C.r := by
    have := (φ.toIntLinearEquiv).finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin C.r ≃ Fin C'.r := finCongr hrr.symm
  let ψ : (Fin C'.r → ℤ) ≃+ (Fin C.r → ℤ) := (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv
  let φ' : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ) := φ
  refine ⟨φ'.trans ψ, fun a => ?_⟩
  have h1 : a ∈ C.Q ↔ φ' a ∈ C'.Q := hφ a
  rw [h1, hC']
  have h2 : ∀ i, (φ'.trans ψ) a i = φ' a (e i) := fun i => rfl
  simp only [h2]
  exact ⟨fun h i => h _, fun h j => by simpa using h (e.symm j)⟩

end MonomialUnits
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
