import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.CoefficientValuation
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {R SB : Type*} [CommRing R] [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.exists_common_denominator (I : Ideal R) (Φ : SB →+* R) (U : R → Prop) (hU1 : U 1) (hUm : ∀ x y, U x → U y → U (x * y))
    (Ud : R → Prop) (hUd1 : Ud 1) (hUdm : ∀ x y, Ud x → Ud y → Ud (x * y))
    {n : ℕ} (xs : Finset (Fin n)) (t : Fin n → R) {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → R)
    (hg : ∀ i, ∃ (e h : SB) (β : Fin n → ℕ) (w d : R), f i * Φ e - Φ h ∈ I ∧
      d * Φ e - (∏ l, t l ^ β l) * w ∈ I ∧ (∀ l ∉ xs, β l = 0) ∧ U w ∧ Ud d) :
    ∃ (s0 : SB) (num : ι → SB) (β : ι → Fin n → ℕ) (w d : R),
      (∀ i, f i * Φ s0 - Φ (num i) ∈ I) ∧
      d * Φ s0 - (∏ l, t l ^ (∑ i, β i l)) * w ∈ I ∧ (∀ l ∉ xs, ∑ i, β i l = 0) ∧ U w ∧ Ud d := by
  choose e h β w d he hd hβ hw hdu using hg
  refine ⟨∏ i, e i, fun i => h i * ∏ j ∈ Finset.univ.erase i, e j, β, ∏ i, w i, ∏ i, d i, fun i => ?_, ?_,
    fun l hl => Finset.sum_eq_zero (fun i _ => hβ i l hl),
    Finset.prod_induction _ U hUm hU1 (fun i _ => hw i), Finset.prod_induction _ Ud hUdm hUd1 (fun i _ => hdu i)⟩
  · have e1 : (∏ j, e j) = e i * ∏ j ∈ Finset.univ.erase i, e j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have key : f i * Φ (∏ j, e j) - Φ (h i * ∏ j ∈ Finset.univ.erase i, e j) =
        (f i * Φ (e i) - Φ (h i)) * Φ (∏ j ∈ Finset.univ.erase i, e j) := by
      rw [e1]; simp only [map_mul]; ring
    rw [key]; exact I.mul_mem_right _ (he i)
  · rw [← Ideal.Quotient.eq]
    have key : ∀ i, Ideal.Quotient.mk I (d i * Φ (e i)) = Ideal.Quotient.mk I ((∏ l, t l ^ β i l) * w i) :=
      fun i => Ideal.Quotient.eq.2 (hd i)
    have e2 : (∏ i, d i) * Φ (∏ i, e i) = ∏ i, (d i * Φ (e i)) := by rw [map_prod, Finset.prod_mul_distrib]
    have e3 : (∏ l, t l ^ (∑ i, β i l)) * ∏ i, w i = ∏ i, ((∏ l, t l ^ β i l) * w i) := by
      rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl (fun l _ => by rw [Finset.prod_pow_eq_pow_sum])
    rw [e2, e3, map_prod, map_prod]
    exact Finset.prod_congr rfl (fun i _ => key i)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type*} [CommRing S] (j₁ : S →+* WittVector p O) :
    Vp.v ((j₁ 1).coeff 0) = 1 := by
  rw [map_one, WittVector.one_coeff_zero, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_mul_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type*} [CommRing S] (j₁ : S →+* WittVector p O) (x y : S)
    (hx : Vp.v ((j₁ x).coeff 0) = 1) (hy : Vp.v ((j₁ y).coeff 0) = 1) : Vp.v ((j₁ (x * y)).coeff 0) = 1 := by
  rw [map_mul, WittVector.mul_coeff_zero, map_mul, hx, hy, one_mul]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.CoefficientValuation
