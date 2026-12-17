import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobianSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantRadiusBound
section

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.prodRadiusLeNormJacDet_of_untiltNormIsValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ProdRadiusLeNormJacDet V n := by
  intro π₀ ρ h E Θ hπ hE hΘ hsub
  classical
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain V
  set ξ := constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) with hξdef
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ := by
    have : ξ = (p : WittVector p O) - WittVector.teichmuller p π₀ * constantCoeff h := by
      simp only [hξdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.constantCoeff_algebraMap]
    rw [this]; exact hD π₀ _ hπ
  obtain ⟨hT1, hmul, _, _, _, hle1, hcong, _, _, _, _⟩ := hN ξ hξ
  have hcc' : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) = ξ := by
    rw [hξdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale]
    simp
  have hw : ∀ i, ∃ w : MvPowerSeries (Fin n) (WittVector p O),
      subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i
        = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * w :=
    fun i => Ideal.mem_span_singleton.1 (hsub i)
  choose w hw using hw
  have hw0 : ∀ i, constantCoeff (w i) = 0 := by
    intro i
    have := congrArg constantCoeff (hw i)
    rw [map_sub, constantCoeff_subst_eq_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.hasSubst_of_constantCoeff_eq_zero Θ hΘ) hΘ (hE i), map_mul, map_mul,
      constantCoeff_X, mul_zero, sub_zero, hcc'] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished V hξ)
  have hlin : ∀ i k, (∑ l, coeff (Finsupp.single l 1) (E i) * coeff (Finsupp.single k 1) (Θ l))
      - (if i = k then WittVector.teichmuller p (ρ i) else 0) ∈ Ideal.span {ξ} := by
    intro i k
    have := congrArg (coeff (Finsupp.single k 1)) (hw i)
    rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_subst Θ hΘ, ← MvPowerSeries.c_eq_algebraMap, coeff_C_mul, coeff_X,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_mul (F := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)), hcc', hw0, mul_zero, add_zero] at this
    rw [Ideal.mem_span_singleton]
    refine ⟨coeff (Finsupp.single k 1) (w i), ?_⟩
    rw [← this]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik, if_neg (fun h => hik (Finsupp.single_left_injective one_ne_zero h).symm)]
      simp
  let ME : Matrix (Fin n) (Fin n) (WittVector p O) :=
    Matrix.of fun i k => coeff (Finsupp.single k 1) (E i)
  let MT : Matrix (Fin n) (Fin n) (WittVector p O) :=
    Matrix.of fun l k => coeff (Finsupp.single k 1) (Θ l)
  have hmat : (Ideal.Quotient.mk (Ideal.span {ξ})).mapMatrix (ME * MT) =
      Matrix.diagonal (fun i =>
        Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (ρ i))) := by
    ext i k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.mul_apply]
    simp only [ME, MT, Matrix.of_apply]
    rw [Ideal.Quotient.eq.2 (hlin i k)]
    split_ifs with hik
    · subst hik; simp
    · simp
  have hdet : Ideal.Quotient.mk (Ideal.span {ξ}) (ME.det * MT.det) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (∏ i, ρ i)) := by
    rw [← Matrix.det_mul, RingHom.map_det, hmat, Matrix.det_diagonal,
      map_prod (WittVector.teichmuller p : O →* WittVector p O), map_prod]
  have hcg := hcong _ _ (Ideal.Quotient.eq.1 hdet)
  rw [hmul, hT1, map_prod] at hcg
  rw [← hcg]
  exact mul_le_of_le_one_right (by positivity) (hle1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.prodRadiusLeNormJacDet (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ProdRadiusLeNormJacDet V n :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.prodRadiusLeNormJacDet_of_untiltNormIsValuation V n (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantRadiusBound
