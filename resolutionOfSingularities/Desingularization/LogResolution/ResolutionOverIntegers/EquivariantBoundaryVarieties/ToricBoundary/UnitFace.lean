import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LinearSectionFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExtendedChartRing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ R) (hy : y ∈ spanIn R S) :
    x * y ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.smul_mem _ (⟨x, hx⟩ : R) hy

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.add_mem _ hx hy

theorem sum_mem_spanIn {R : Subalgebra k K} {S : Set K} {ι : Type*} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, f i ∈ spanIn R S) : (∑ i ∈ t, f i) ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.sum_mem _ h

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S := by
  unfold spanIn
  exact Submodule.zero_mem _

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul c x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem c.2 hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T := by
  unfold spanIn
  exact Submodule.span_mono h

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem_spanIn
  | add x y _ _ hx hy => exact add_mem_spanIn hx hy
  | smul c x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_spanIn (hle c.2) hx

theorem isUnitIn_localizationAt_iff {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) (b : B) :
    IsUnitIn (localizationAt B P) (b : K) ↔ b ∉ P := by
  constructor
  · rintro ⟨-, hb0, hinv⟩ hbP
    obtain ⟨a, c, hc, hac⟩ := (mem_localizationAt_iff hP).1 hinv
    have hc0 := coe_ne_zero_of_notMem hc
    have h1 : ((b * a : B) : K) = (c : K) := by
      push_cast
      have : (b : K) * (b : K)⁻¹ = 1 := mul_inv_cancel₀ hb0
      rw [hac, mul_div_assoc'] at this
      rw [div_eq_one_iff_eq hc0] at this
      exact this
    have h2 : b * a = c := Subtype.ext h1
    exact hc (h2 ▸ P.mul_mem_right a hbP)
  · intro hb
    exact ⟨le_localizationAt B P b.2, coe_ne_zero_of_notMem hb, inv_mem_localizationAt b hb⟩

theorem not_isUnitIn_iff_mem_primeOverNonprimeFractions {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) {x : K} (hx : x ∈ localizationAt B P) :
    ¬ IsUnitIn (localizationAt B P) x ↔ x ∈ primeOverNonprimeFractions B P := by
  constructor
  · intro h
    exact nonUnitsIn_subset_primeOverNonprimeFractions hP ⟨hx, h⟩
  · intro hx' hu
    have h1 : (1 : K) ∈ spanIn (localizationAt B P) {x} := by
      have : (1 : K) = x⁻¹ * x := (inv_mul_cancel₀ hu.2.1).symm
      rw [this]
      exact mul_mem_spanIn hu.2.2 (Submodule.subset_span rfl)
    exact one_notMem_primeOverNonprimeFractions hP (spanIn_subset_primeOverNonprimeFractions hP (by rintro _ rfl; exact hx') h1)

theorem not_isUnitIn_of_mem_spanIn {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) {S : Set K}
    (hS : ∀ x ∈ S, x ∈ localizationAt B P ∧ ¬ IsUnitIn (localizationAt B P) x) {y : K} (hy : y ∈ spanIn (localizationAt B P) S) :
    ¬ IsUnitIn (localizationAt B P) y := by
  have hyR : y ∈ localizationAt B P := spanIn_subset_of_subset (fun x hx => (hS x hx).1) hy
  rw [not_isUnitIn_iff_mem_primeOverNonprimeFractions hP hyR]
  exact spanIn_subset_primeOverNonprimeFractions hP (fun x hx => (not_isUnitIn_iff_mem_primeOverNonprimeFractions hP (hS x hx).1).1 (hS x hx).2) hy

theorem isUnitIn_mul_iff {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R (x * y) ↔ IsUnitIn R x ∧ IsUnitIn R y := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [this]
      exact R.mul_mem hy hinv
    · have : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [this]
      exact R.mul_mem hx hinv
  · rintro ⟨⟨-, hx0, hxi⟩, ⟨-, hy0, hyi⟩⟩
    refine ⟨R.mul_mem hx hy, mul_ne_zero hx0 hy0, ?_⟩
    rw [mul_inv]
    exact R.mul_mem hxi hyi

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {r : ℕ}

theorem isFace_setOf_isUnitIn_unitMonomial (R : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) : IsFace Q {q | q ∈ Q ∧ IsUnitIn R (unitMonomial e q)} where
  sub := fun _ h => h.1
  zero := ⟨Q.zero_mem, by rw [unitMonomial_zero]; exact isUnitIn_one R⟩
  add := fun a ha b hb => by
    constructor
    · rintro ⟨-, h⟩
      rw [unitMonomial_add, isUnitIn_mul_iff (hQR a ha) (hQR b hb)] at h
      exact ⟨⟨ha, h.1⟩, ⟨hb, h.2⟩⟩
    · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
      refine ⟨Q.add_mem ha hb, ?_⟩
      rw [unitMonomial_add, isUnitIn_mul_iff (hQR a ha) (hQR b hb)]
      exact ⟨h1, h2⟩

theorem exists_supporting_addMonoidHom_of_isFace {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)} (hQ : IsToric Q) (hF : IsFace Q F) :
    ∃ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) ∧ (∀ q ∈ F, lam q = 0) ∧ (∀ q ∈ Q, q ∉ F → 0 < lam q) := by
  by_contra hno
  push Not at hno
  by_cases hall : ∀ q ∈ Q, q ∈ F
  · obtain ⟨q, hq, hqF, -⟩ := hno 0 (fun _ _ => le_rfl) (fun _ _ => rfl)
    exact hqF (hall q hq)
  push Not at hall
  obtain ⟨q₀, hq₀, hq₀F⟩ := hall
  have hToricFaceDuality : LaurentLocalization.ToricFaceDuality := toricFaceDuality
  obtain ⟨b, hb, f, hf, hwf⟩ := hToricFaceDuality Q F hQ hF.sub hF.zero hF.add (-q₀) (fun lam h0 hF0 hpos => by
    obtain ⟨q, hq, hqF, hle⟩ := hno lam h0 hF0
    exact absurd (hpos q hq hqF) (not_lt.2 hle))
  have : q₀ + b = f := by rw [← hwf]; abel
  have h2 := (hF.add q₀ hq₀ b hb).1 (this ▸ hf)
  exact hq₀F h2.1

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
