import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem span_xi_eq_of_move {P Q : UntiltPoint Vp k K' t} (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove none X' P Q true) :
    Ideal.span {P.ξ} = Ideal.span {Q.ξ} :=
  hM.2.2.1.1

theorem sameValueAt_algebraMap_of_move {P Q : UntiltPoint Vp k K' t} (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove none X' P Q true) (f : K)
    (hP : algebraMap K K' f ∈ P.R)
    (hQ : algebraMap K K' f ∈ Q.R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameValueAt P Q (algebraMap K K' f) hP hQ :=
  (hM.2.2.1.2 f).2 hP hQ

theorem seminorm_coordinate_eq_of_move (hCy : UntiltFieldIsValued Vp) {P Q : UntiltPoint Vp k K' t} (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove none X' P Q true)
    (i : Fin l) :
    Q.seminorm (X'.v i) = P.seminorm (X'.v i) := by
  obtain ⟨vb, c, hP, hQ, hc⟩ := hM.2.2.2 i
  have hc' : Vp.v (c - 1) < 1 := by simpa using hc
  rw [seminorm_eq_uNorm_teichmuller_of_isTiltAt hCy P hP, seminorm_eq_uNorm_teichmuller_of_isTiltAt hCy Q hQ, map_mul, uNorm_mul_unit _ _ ((isUnit_of_v_sub_one_lt_one hc').map _),
    uNorm_congr_of_span_eq (span_xi_eq_of_move hM)]

theorem seminorm_homogeneous_eq_of_move (hCy : UntiltFieldIsValued Vp) {P Q : UntiltPoint Vp k K' t} (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove none X' P Q true)
    (hpos : ∀ i, 0 < P.seminorm (X'.v i)) {d : Fin l → ℤ} {s : K'} (hs : s ∈ X'.F.G.pc d) (hsP : s ∈ P.R)
    (hsQ : s ∈ Q.R) : Q.seminorm s = P.seminorm s := by
  classical
  obtain ⟨h, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' hs
  have hposQ : ∀ i, 0 < Q.seminorm (X'.v i) := fun i => by rw [seminorm_coordinate_eq_of_move hCy hM]; exact hpos i
  have uP := fun i => isUnit_of_seminorm_pos hCy P (hpos i)
  have uQ := fun i => isUnit_of_seminorm_pos hCy Q (hposQ i)
  have hv0 : ∀ i, X'.v i ≠ 0 := X'.indep.ne_zero
  set Pd := ∏ i, X'.v i ^ d i with hPd
  set Pn := ∏ i, X'.v i ^ (-d i).toNat with hPn
  set Pm := ∏ i, X'.v i ^ (d i).toNat with hPm
  have key : Pd * Pn = Pm := by
    rw [hPd, hPn, hPm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_add₀ (hv0 i), ← zpow_natCast]
    congr 1
    omega
  have hPm0 : Pm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hv0 i)
  have hinv : ∏ i, (X'.v i)⁻¹ ^ (d i).toNat = Pm⁻¹ := by
    rw [hPm, ← Finset.prod_inv_distrib]; simp [inv_pow]
  have ha : algebraMap K K' h = algebraMap K K' h * Pd * Pn * Pm⁻¹ := by
    rw [mul_assoc (algebraMap K K' h) Pd Pn, key, mul_assoc, mul_inv_cancel₀ hPm0, mul_one]
  have memA : ∀ (T : UntiltPoint Vp k K' t), (∀ i, IsUnitIn T.R (X'.v i)) → algebraMap K K' h * Pd ∈ T.R →
      algebraMap K K' h ∈ T.R := by
    intro T hT hsT
    rw [ha, ← hinv]
    exact T.R.mul_mem (T.R.mul_mem hsT (prod_mem fun i _ => pow_mem (hT i).1 _))
      (prod_mem fun i _ => pow_mem (hT i).2.2 _)
  have haP := memA P uP hsP
  have haQ := memA Q uQ hsQ
  have heq : algebraMap K K' h * Pd * Pn = algebraMap K K' h * Pm := by rw [mul_assoc, key]
  have val : ∀ (T : UntiltPoint Vp k K' t), (∀ i, IsUnitIn T.R (X'.v i)) → algebraMap K K' h * Pd ∈ T.R →
      algebraMap K K' h ∈ T.R →
      T.seminorm (algebraMap K K' h * Pd) * ∏ i, T.seminorm (X'.v i) ^ (-d i).toNat =
        T.seminorm (algebraMap K K' h) * ∏ i, T.seminorm (X'.v i) ^ (d i).toNat := by
    intro T hT hsT haT
    have e := congrArg T.seminorm heq
    rw [valuation_mul hCy T hsT (prod_mem fun i _ => pow_mem (hT i).1 _),
      valuation_mul hCy T haT (prod_mem fun i _ => pow_mem (hT i).1 _),
      seminorm_prod hCy T _ _ (fun i => pow_mem (hT i).1 _),
      seminorm_prod hCy T _ _ (fun i => pow_mem (hT i).1 _)] at e
    simp only [seminorm_pow hCy T (hT _).1] at e
    exact e
  have eP := val P uP hsP haP
  have eQ := val Q uQ hsQ haQ
  have hK := valuation_eq_of_span_untiltGenerator_eq_of_sameValueAt hCy P Q (span_xi_eq_of_move hM) haP haQ (sameValueAt_algebraMap_of_move hM h haP haQ)
  simp only [seminorm_coordinate_eq_of_move hCy hM] at eQ
  rw [← hK] at eQ
  have hX : (0 : ℝ) < ∏ i, P.seminorm (X'.v i) ^ (-d i).toNat :=
    Finset.prod_pos fun i _ => pow_pos (hpos i) _
  exact mul_right_cancel₀ hX.ne' (eQ.trans eP.symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm
