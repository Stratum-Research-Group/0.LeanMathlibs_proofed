import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.BallRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.TeichmullerMonomials
section
open MvPowerSeries NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_powerSeriesExtension_monomial_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) :
    ∃ W, IsUnit W ∧ J (∏ i, C.coord i ^ C.α i) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p (∏ i, τ i ^ C.α i)) * W := by
  classical
  let M : O →* MvPowerSeries (Fin n) (WittVector p O) :=
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))).toMonoidHom.comp
      (WittVector.teichmuller p)
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∃ w, IsUnit w ∧
      J (C.coord i) ^ C.α i = M (τ i ^ C.α i) * w := by
    intro i _
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hx
      have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hx]
      have h1 : IsUnit (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) :=
        MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
      refine ⟨(algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) w * (1 + X i)) ^ C.α i,
        ((hw.map _).mul h1).pow _, ?_⟩
      rw [hG.2 i, hν, he]
      simp only [M, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_pow, map_mul]
      rw [← mul_pow]; congr 1; ring
    · have h0 : C.α i = 0 := C.α_zero i hx
      exact ⟨1, isUnit_one, by simp [h0]⟩
  obtain ⟨W, hW, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_prod_eq_map_prod_mul M Finset.univ _ _ hi
  refine ⟨W, hW, ?_⟩
  rw [map_prod]
  simp only [map_pow]
  rw [e]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_map_monomial_eq_teichmuller_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C.xs → δ l = 0) :
    ∃ w, IsUnit w ∧ j (∏ l, C.coord l ^ δ l) = WittVector.teichmuller p (∏ l, τ l ^ δ l) * w := by
  classical
  have hi : ∀ l ∈ (Finset.univ : Finset (Fin n)), ∃ w, IsUnit w ∧
      j (C.coord l) ^ δ l = WittVector.teichmuller p (τ l ^ δ l) * w := by
    intro l _
    by_cases hx : l ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 l hx
      exact ⟨w ^ δ l, hw.pow _, by rw [he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by simp [hδ l hx]⟩
  obtain ⟨w, hw, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_prod_eq_map_prod_mul (WittVector.teichmuller p : O →* WittVector p O) Finset.univ _ _ hi
  refine ⟨w, hw, ?_⟩
  rw [map_prod]; simp only [map_pow]; rw [e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.ne_zero_of_isLift_of_mem_logCoords (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (l : Fin n) (hl : l ∈ C.xs) : τ l ≠ 0 := by
  intro h0
  apply hL.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.prod_pow_ne_zero_of_isLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C.xs → δ l = 0) :
    (∏ l, τ l ^ δ l) ≠ 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  by_cases hx : l ∈ C.xs
  · exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.ne_zero_of_isLift_of_mem_logCoords V C j τ hL l hx)
  · rw [hδ l hx, pow_zero]; exact one_ne_zero

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.TeichmullerMonomials
