import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialUnits
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExponentEqZero : MonomialUnitExponentEqZero k) {R : Subalgebra k K} (hR : IsPoint R)
  {T : Set K} (hT : T ⊆ R)
include hMonomialUnitExponentEqZero hR

theorem eq_of_isUnitIn_div_laurentMonomial (D : LogCoordinates R T) {b b' : Fin D.r → ℤ} (h : IsUnitIn R (laurentMonomial D.e b / laurentMonomial D.e b')) : b = b' :=
  sub_eq_zero.1 (hMonomialUnitExponentEqZero K (fun _ => T) R hR D _ (by rwa [laurentMonomial_sub]))

include hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hT

theorem exists_isUnitIn_div_laurentMonomial (C C' : LogCoordinates R T) (c : Fin C.r → ℤ) : ∃ b, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e b) := by
  have hc : c ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := C.gen ▸ AddSubgroup.mem_top c
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨hM, -⟩ := hMonomialsMemMono K (fun _ => T) R hR hT C x hx
    obtain ⟨b, -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (fun _ => T) R hR C' _ hM
    exact ⟨b, hu⟩
  | zero => exact ⟨0, by rw [MonomialNonUnits.laurentMonomial_zero, MonomialNonUnits.laurentMonomial_zero, div_one]; exact MonomialNonUnits.isUnitIn_one R⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, h1⟩ := hx
    obtain ⟨b2, h2⟩ := hy
    exact ⟨b1 + b2, by rw [MonomialNonUnits.laurentMonomial_add, MonomialNonUnits.laurentMonomial_add]; exact isUnitIn_mul_div_mul h1 h2⟩
  | neg x _ hx =>
    obtain ⟨b, h⟩ := hx
    exact ⟨-b, by rw [laurentMonomial_neg, laurentMonomial_neg, inv_div_inv]; exact isUnitIn_div_symm h⟩

theorem exists_addMonoidHom_isUnitIn_div_laurentMonomial (C C' : LogCoordinates R T) :
    ∃ g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ), ∀ c, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c)) := by
  choose g hg using exists_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C'
  refine ⟨AddMonoidHom.mk' g fun c1 c2 => ?_, fun c => hg c⟩
  apply eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C'
  have h1 := isUnitIn_div_symm (hg (c1 + c2))
  have h2 := isUnitIn_mul_div_mul (hg c1) (hg c2)
  rw [← MonomialNonUnits.laurentMonomial_add, ← MonomialNonUnits.laurentMonomial_add] at h2
  exact isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) h1 h2

theorem map_mem_monoid_of_isUnitIn_div (C C' : LogCoordinates R T) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ))
    (hg : ∀ c, IsUnitIn R (laurentMonomial C.e c / laurentMonomial C'.e (g c))) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : g a ∈ C'.Q := by
  obtain ⟨hM, -⟩ := hMonomialsMemMono K (fun _ => T) R hR hT C a ha
  obtain ⟨b, hb, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (fun _ => T) R hR C' _ hM
  have : g a = b := eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C' (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (isUnitIn_div_symm (hg a)) hu)
  rw [this]; exact hb

theorem exists_addEquiv_monoid_iff (C C' : LogCoordinates R T) :
    ∃ φ : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ), ∀ a, a ∈ C.Q ↔ φ a ∈ C'.Q := by
  obtain ⟨g, hg⟩ := exists_addMonoidHom_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C'
  obtain ⟨h, hh⟩ := exists_addMonoidHom_isUnitIn_div_laurentMonomial hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C' C
  have hgh : ∀ c, h (g c) = c := fun c =>
    (eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hg c) (hh (g c)))).symm
  have hhg : ∀ b, g (h b) = b := fun b =>
    (eq_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentEqZero hR C' (isUnitIn_div_trans (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hh b) (hg (h b)))).symm
  refine ⟨{ toFun := g, invFun := h, left_inv := hgh, right_inv := hhg, map_add' := g.map_add }, fun a => ?_⟩
  show a ∈ C.Q ↔ g a ∈ C'.Q
  refine ⟨map_mem_monoid_of_isUnitIn_div hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C C' g hg, fun ha => ?_⟩
  have := map_mem_monoid_of_isUnitIn_div hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT C' C h hh ha
  rwa [hgh] at this

end

theorem exists_addEquiv_monoid_iff_nonneg_of_isPoint (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hMonomialUnitExponentEqZero : MonomialUnitExponentEqZero k) {R : Subalgebra k K} (hR : IsPoint R)
    {S : Set K} (C C' : LogCoordinates R S) (hC' : ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i := by
  obtain ⟨a₀, ha₀, -, hr⟩ := C.bdry
  have hT : ({laurentMonomial C.e a₀} : Set K) ⊆ R := by
    rintro x rfl; exact MonomialNonUnits.laurentMonomial_mem_of_mem_monoid C ha₀
  obtain ⟨φ, hφ⟩ := exists_addEquiv_monoid_iff hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hMonomialUnitExponentEqZero hR hT (ofRadicalEq C hr) (ofRadicalEq C' hr)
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
