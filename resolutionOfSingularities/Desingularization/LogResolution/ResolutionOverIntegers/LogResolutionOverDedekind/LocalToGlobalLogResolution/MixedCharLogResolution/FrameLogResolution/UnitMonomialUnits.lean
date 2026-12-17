import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialNormalizationDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional)
open scoped BigOperators
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (O : Subalgebra k K) : IsUnitIn O (1 : K) :=
  ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩

theorem isUnitIn_mul {O : Subalgebra k K} {x y : K} (hx : IsUnitIn O x) (hy : IsUnitIn O y) : IsUnitIn O (x * y) := by
  refine ⟨O.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact O.mul_mem hx.2.2 hy.2.2

theorem isUnitIn_inv {O : Subalgebra k K} {x : K} (hx : IsUnitIn O x) : IsUnitIn O x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {O : Subalgebra k K} {x : K} (hx : IsUnitIn O x) (n : ℕ) : IsUnitIn O (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one O
  | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_zpow {O : Subalgebra k K} {x : K} (hx : IsUnitIn O x) (n : ℤ) : IsUnitIn O (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow hx m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow hx m)

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {x y : K} (hx : x ∈ nonUnitsIn O) (hy : y ∈ O) : x * y ∈ nonUnitsIn O := by
  refine ⟨O.mul_mem hx.1 hy, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl
    exact hu.2.1 (zero_mul y)
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact hu.2.1 (mul_zero x)
    have e : y * (x * y)⁻¹ = x⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
    rw [← e]
    exact O.mul_mem hy hu.2.2

theorem unitMonomial_sub {n : ℕ} (e : Fin n → Kˣ) (a b : Fin n → ℤ) :
    unitMonomial e (a - b) = unitMonomial e a * (unitMonomial e b)⁻¹ := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg]

theorem isUnitIn_unitMonomial_sum_smul {O : Subalgebra k K} {r n : ℕ} (e : Fin r → Kˣ) (t : Fin n → Fin r → ℤ) (c : Fin n → ℤ)
    (h : ∀ l, c l = 0 ∨ IsUnitIn O (unitMonomial e (t l))) : IsUnitIn O (unitMonomial e (∑ l, c l • t l)) := by
  classical
  have key : ∀ s : Finset (Fin n), IsUnitIn O (unitMonomial e (∑ l ∈ s, c l • t l)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty, unitMonomial_zero]
      exact isUnitIn_one O
    · intro l s hl ih
      rw [Finset.sum_insert hl, unitMonomial_add, unitMonomial_zsmul]
      refine isUnitIn_mul ?_ ih
      rcases h l with h0 | hu
      · rw [h0, zpow_zero]
        exact isUnitIn_one O
      · exact isUnitIn_zpow hu _
  exact key Finset.univ

theorem exists_eq_sub_add_sum_of_isUnitIn {R : Subalgebra k K} {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {t : Fin n → Fin r → ℤ} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)}
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hφu : ∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φ i q = 0) (hφt : ∀ i j, φ i (t j) = if i = j then 1 else 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
        IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) (x : Fin r → ℤ) :
    ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn R (unitMonomial e f₁) ∧ IsUnitIn R (unitMonomial e f₂) ∧ x = f₁ - f₂ + ∑ i, φ i x • t i := by
  have hφs : ∀ (c : Fin n → ℤ) i, φ i (∑ l, c l • t l) = c i := by
    intro c i
    rw [map_sum]
    simp only [map_zsmul, hφt, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have hQ : ∀ a ∈ Q, ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn R (unitMonomial e f₁) ∧ IsUnitIn R (unitMonomial e f₂) ∧
      ∃ c : Fin n → ℤ, a = f₁ - f₂ + ∑ i, c i • t i := by
    intro a ha
    obtain ⟨c, f₁, f₂, h1, h2, hu1, hu2, he⟩ := hdec a ha
    refine ⟨f₁, h1, f₂, h2, hu1, hu2, fun i => (c i : ℤ), ?_⟩
    have hcs : ∑ i, (c i : ℤ) • t i = ∑ i, c i • t i :=
      Finset.sum_congr rfl (fun i _ => natCast_zsmul _ _)
    rw [hcs, eq_sub_of_add_eq he]
    abel
  obtain ⟨a, ha, b, hb, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_eq_sub_of_closure_eq_top hgen x
  obtain ⟨f₁, h1, f₂, h2, u1, u2, c, hc⟩ := hQ a ha
  obtain ⟨g₁, g1, g₂, g2, v1, v2, d, hd⟩ := hQ b hb
  have hS : ∀ i, φ i (a - b) = c i - d i := by
    intro i
    rw [hc, hd]
    simp only [map_sub, map_add, hφs, hφu i f₁ h1 u1, hφu i f₂ h2 u2, hφu i g₁ g1 v1, hφu i g₂ g2 v2]
    ring
  refine ⟨f₁ + g₂, Q.add_mem h1 g2, f₂ + g₁, Q.add_mem h2 g1, by rw [unitMonomial_add]; exact isUnitIn_mul u1 v2,
    by rw [unitMonomial_add]; exact isUnitIn_mul u2 v1, ?_⟩
  have hsum : ∑ i, φ i (a - b) • t i = ∑ i, c i • t i - ∑ i, d i • t i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hS, sub_smul])
  rw [hsum]
  nth_rewrite 1 [hc]
  nth_rewrite 1 [hd]
  abel
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
