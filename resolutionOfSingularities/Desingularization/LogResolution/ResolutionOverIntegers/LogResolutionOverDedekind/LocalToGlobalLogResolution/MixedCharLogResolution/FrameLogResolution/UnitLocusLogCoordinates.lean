import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional)
open scoped BigOperators
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : IsUnitIn R x) : IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  exact fun a ha => Algebra.subset_adjoin (Or.inl ha)

theorem apply_nonneg_and_eq_zero_of_mem_nonUnitsIn {R O : Subalgebra k K} {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {t : Fin n → Fin r → ℤ} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} (hRO : R ≤ O) (i : Fin n)
    (hti : unitMonomial e (t i) ∈ nonUnitsIn O) (hoth : ∀ l, l ≠ i → IsUnitIn O (unitMonomial e (t l))) {q : Fin r → ℤ}
    (hrep : ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn R (unitMonomial e f₁) ∧ IsUnitIn R (unitMonomial e f₂) ∧ q = f₁ - f₂ + ∑ l, φ l q • t l) :
    (unitMonomial e q ∈ O → 0 ≤ φ i q) ∧ (IsUnitIn O (unitMonomial e q) → φ i q = 0) := by
  classical
  obtain ⟨f₁, -, f₂, -, u1, u2, hq⟩ := hrep
  have hsum : ∑ l, (φ l q - if l = i then φ i q else 0) • t l = ∑ l, φ l q • t l - φ i q • t i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs_eq : q - φ i q • t i = (f₁ - f₂) + ∑ l, (φ l q - if l = i then φ i q else 0) • t l := by
    rw [hsum]
    nth_rewrite 1 [hq]
    abel
  have hs : IsUnitIn O (unitMonomial e (q - φ i q • t i)) := by
    rw [hs_eq, unitMonomial_add, unitMonomial_sub]
    refine isUnitIn_mul (isUnitIn_mul (isUnitIn_of_le hRO u1) (isUnitIn_inv (isUnitIn_of_le hRO u2)))
      (isUnitIn_unitMonomial_sum_smul e t _ fun l => ?_)
    by_cases h : l = i
    · left; rw [if_pos h, h, sub_self]
    · right; exact hoth l h
  have hsplit : unitMonomial e q = unitMonomial e (q - φ i q • t i) * unitMonomial e (t i) ^ (φ i q) := by
    rw [← unitMonomial_zsmul, ← unitMonomial_add, sub_add_cancel]
  have hti0 : unitMonomial e (t i) ∈ O := hti.1
  have hnn : unitMonomial e q ∈ O → 0 ≤ φ i q := by
    intro hqO
    rcases Int.eq_nat_or_neg (φ i q) with ⟨m, hm | hm⟩
    · rw [hm]; exact Int.natCast_nonneg m
    · rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [hm, h0]; simp
      · exfalso
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have e1 : unitMonomial e (q - φ i q • t i) = unitMonomial e (t i) * (unitMonomial e q * unitMonomial e (t i) ^ m') := by
          rw [hm, neg_smul, sub_neg_eq_add, natCast_zsmul, unitMonomial_add, unitMonomial_nsmul, pow_succ]
          ring
        have := mul_mem_nonUnitsIn hti (O.mul_mem hqO (O.pow_mem hti0 m'))
        rw [← e1] at this
        exact this.2 hs
  refine ⟨hnn, fun hu => ?_⟩
  have h0 := hnn hu.1
  rcases Int.eq_nat_or_neg (φ i q) with ⟨m, hm | hm⟩
  · rcases Nat.eq_zero_or_pos m with hz | hpos
    · rw [hm, hz]; simp
    · exfalso
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e1 : unitMonomial e q = unitMonomial e (t i) * (unitMonomial e (q - φ i q • t i) * unitMonomial e (t i) ^ m') := by
        rw [hsplit, hm, zpow_natCast, pow_succ]
        ring
      have := mul_mem_nonUnitsIn hti (O.mul_mem hs.1 (O.pow_mem hti0 m'))
      rw [← e1] at this
      exact this.2 hu
  · omega

theorem hasLogCoordinatesOnUnitLocus_of_le {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A A' : Subalgebra k K} {r : ℕ}
    {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hQQ' : Q ≤ Q') (hmem' : ∀ q ∈ Q', unitMonomial e q ∈ A')
    (hdown : ∀ R' ∈ spec A', IsUnitIn R' (unitMonomial e α) → R' ∈ spec A) (hPts : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus π D A Q e α) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus π D A' Q' e α := by
  intro R' hR' hu
  have hRA := hdown R' hR' hu
  have hA'R : A' ≤ R' := le_of_mem_spec hR'
  obtain ⟨C, hCQ, t, φ, ht, hφF, hφu, hφt, hdec, hCe, hc1, hc2⟩ := hPts R' hRA hu
  have hrep := exists_eq_sub_add_sum_of_isUnitIn (R := R') hgen hφu hφt hdec
  have hnn : ∀ i, ∀ q ∈ Q', 0 ≤ φ i q ∧ (IsUnitIn R' (unitMonomial e q) → φ i q = 0) := by
    intro i q hq
    obtain ⟨j, O, hO, hRO, hti, hoth⟩ := hc1 i
    have h := apply_nonneg_and_eq_zero_of_mem_nonUnitsIn (Q := Q) hRO i hti hoth (hrep q)
    exact ⟨h.1 (hRO (hA'R (hmem' q hq))), fun hu' => h.2 (isUnitIn_of_le hRO hu')⟩
  refine ⟨C, hCQ, t, φ, fun i => hQQ' (ht i), fun i => ?_, fun i q hq hu' => (hnn i q hq).2 hu', hφt,
    fun a ha => ?_, hCe, hc1, hc2⟩
  · refine ⟨fun q hq => (hnn i q hq).1, ⟨t i, hQQ' (ht i), by rw [hφt, if_pos rfl]⟩, fun b hb => ?_⟩
    obtain ⟨a₁, h1, a₂, h2, h3, h4, h5⟩ := (hφF i).2.2 b hb
    exact ⟨a₁, hQQ' h1, a₂, hQQ' h2, h3, h4, h5⟩
  · obtain ⟨f₁, h1, f₂, h2, u1, u2, hx⟩ := hrep a
    refine ⟨fun i => (φ i a).toNat, f₁, f₂, hQQ' h1, hQQ' h2, u1, u2, ?_⟩
    have hcs : ∑ i, (φ i a).toNat • t i = ∑ i, φ i a • t i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hnn i a ha).1]
    rw [hcs]
    nth_rewrite 1 [hx]
    abel
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
