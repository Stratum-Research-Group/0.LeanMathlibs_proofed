import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRingInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NonvanishingCoordinates
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ne_zero_of_isPartOfRegularSystemOfParameters {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} {x : Fin s → R} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x) (l : Fin s) :
    x l ≠ 0 := by
  obtain ⟨h, hli⟩ := hx
  intro h0
  apply hli.ne_zero l
  have hz : (⟨x l, h l⟩ : maximalIdeal R) = 0 := Subtype.ext h0
  rw [hz, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ringHom_ext_of_localization_int {Λ X : Type u} [CommRing Λ] [CommRing X] (M : Submonoid ℤ) [IsLocalization M Λ]
    (f g : Λ →+* X) : f = g :=
  IsLocalization.ringHom_ext M (RingHom.ext_int _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotient_coord_ne_zero {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (z : Ideal S')
    [(z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime]
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime
      (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) (Ideal.Quotient.mk (Ideal.span {C'.equation p})
        (C'.coord (C'.xs.orderEmbOfFin rfl i))))) :
    ∀ i ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (C'.coord i) ≠ 0 := by
  intro i hi
  obtain ⟨l, hl⟩ : ∃ l, C'.xs.orderEmbOfFin rfl l = i := by
    have hr := Finset.range_orderEmbOfFin C'.xs rfl
    have hi' : i ∈ Set.range (C'.xs.orderEmbOfFin rfl) := by rw [hr]; exact hi
    exact hi'
  have hne := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ne_zero_of_isPartOfRegularSystemOfParameters hrsp l
  rw [hl] at hne
  exact hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_monomial_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (j : S' →+* WittVector p O) (τ : Fin n → O) (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j τ) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p)))
    (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j (∏ l, C'.coord l ^ δ l)) ≠ 0 := by
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  have hpow : ∀ (x : WittVector p O) (k : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) x ^ k := by
    intro x k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  rw [map_prod]
  have hprod : ∀ (s : Finset (Fin n)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (∏ l ∈ s, j (C'.coord l ^ δ l)) =
      ∏ l ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j (C'.coord l ^ δ l)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hunit 1 isUnit_one
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]
  rw [hprod]
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  by_cases hl' : l ∈ C'.xs
  · rw [map_pow, hpow]
    refine pow_ne_zero _ ?_
    obtain ⟨w, hw, he⟩ := hl.1 l hl'
    rw [he, hmul, hT, hunit w hw, mul_one]
    intro h0
    have hτ0 : τ l = 0 := V.eq_zero _ h0
    apply hl.2.1
    exact Finset.prod_eq_zero (Finset.mem_univ l)
      (by rw [hτ0]; exact zero_pow (by have := C'.α_pos l hl'; omega))
  · rw [hδ l hl', pow_zero, map_one, hunit 1 isUnit_one]
    exact one_ne_zero

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NonvanishingCoordinates
