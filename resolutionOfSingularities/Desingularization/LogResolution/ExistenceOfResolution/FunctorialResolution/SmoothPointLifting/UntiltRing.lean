import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.UntiltRing
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.isLocalRing_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := (hC ξ hξ).2.1
  have hnu : ∀ a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ, a ∈ nonunits (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ a < 1 := by
    intro a
    constructor
    · intro ha
      exact lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ a)
        (fun h => ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isUnit_of_untiltRingNorm_eq_one Vp ξ hC hξ a h))
    · intro ha hu
      obtain ⟨u, rfl⟩ := hu
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (↑u⁻¹)
      rw [u.mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_one Vp ξ hC hξ] at h1
      have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ (↑u⁻¹ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)
      have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ ↑u * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ ↑u⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2) ha
      rw [← h1] at h3
      exact lt_irrefl _ h3
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [hnu] at ha hb ⊢
  exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_add_le Vp ξ hC hξ a b) (max_lt ha hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.prime_not_isUnit_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := by
  obtain ⟨a, w, ha, -, hξe⟩ := hξ
  rintro ⟨u, hu⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)
  have h1 : Ideal.Quotient.mk (Ideal.span {ξ}) ((p : WittVector p O) * y) = 1 := by
    rw [map_mul, hy, map_natCast, ← hu, u.mul_inv]
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
  obtain ⟨z, hz⟩ := h1
  have h2 := congrArg (WittVector.constantCoeff (p := p) (R := O)) hz
  rw [hξe] at h2
  simp only [map_mul, map_add, map_sub, map_one, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h2
  have hu' : IsUnit a := IsUnit.of_mul_eq_one (-(z.coeff 0)) (by linear_combination (-1 : O) * h2)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.valuation_eq_one_of_isUnit Vp.v Vp.le_one hu'
  exact absurd this (ne_of_lt ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.isAlgClosed_residueField_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    [IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)] : IsAlgClosed (IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) := by
  have hroot := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltRingMonicHasRoot Vp hAC ξ hξ
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hirr
  obtain ⟨F, hFm, hFd, hFmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts f).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective f)) hf
  obtain ⟨x, hx⟩ := hroot F hFmon (by rw [hFd]; exact hirr.natDegree_pos)
  refine ⟨IsLocalRing.residue _ x, ?_⟩
  rw [← hFm, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.charP_residueField_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) [IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)] :
    CharP (IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (IsLocalRing.residue (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.prime_not_isUnit_untiltRing Vp ξ hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_algebraicIndependent_residueField (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (ξ : WittVector p O) [IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)]
    [CharP (IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) p] (N : ℕ) :
    ∃ τ : Fin N → IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ),
      @AlgebraicIndependent _ (ZMod p) _ τ _ _ (ZMod.algebra _ p) := by
  classical
  let _ : Algebra (ZMod p) (IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) := ZMod.algebra _ p
  let w : MvPolynomial (Fin N) (ZMod p) → ℝ≥0 := fun f => if f = 0 then 0 else 1
  have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w := by
    refine ⟨by simp [w], by simp [w], fun x y => ?_, fun x y => ?_⟩
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [w, hx, hy]
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [w, hx, hy, hxy]
  have hw1 : ∀ f, w f ≤ 1 := fun f => by by_cases hf : f = 0 <;> simp [w, hf]
  obtain ⟨τ, hτ⟩ := hF1 N w hw hw1
  let T : Fin N → WittVector p O := fun i => WittVector.teichmuller p (τ i)
  let π : WittVector p O →+* IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :=
    (IsLocalRing.residue _).comp (Ideal.Quotient.mk _)
  refine ⟨fun i => π (T i), ?_⟩
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro f hf0
  by_contra hf
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.intCast_surjective (n := p)) f
  have hc : WittVector.constantCoeff (MvPolynomial.eval₂ (Int.castRingHom (WittVector p O)) T F) =
      MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O) τ (MvPolynomial.map (Int.castRingHom (ZMod p)) F) := by
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    exact Subsingleton.elim _ _
  have hu : IsUnit (WittVector.constantCoeff (MvPolynomial.eval₂ (Int.castRingHom (WittVector p O)) T F)) := by
    rw [hc]
    have h1 := hτ (MvPolynomial.map (Int.castRingHom (ZMod p)) F)
    simp only [w, if_neg hf] at h1
    exact isUnit_of_dvd_one (Vp.dvd_of_le 1 _ (by rw [← h1, map_one]))
  have hX : IsUnit (MvPolynomial.eval₂ (Int.castRingHom (WittVector p O)) T F) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero _).2 (by simpa using hu)
  have hπ : π (MvPolynomial.eval₂ (Int.castRingHom (WittVector p O)) T F) =
      MvPolynomial.aeval (fun i => π (T i)) (MvPolynomial.map (Int.castRingHom (ZMod p)) F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hπ] at hf0
  exact (hX.map π).ne_zero hf0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.UntiltRing
