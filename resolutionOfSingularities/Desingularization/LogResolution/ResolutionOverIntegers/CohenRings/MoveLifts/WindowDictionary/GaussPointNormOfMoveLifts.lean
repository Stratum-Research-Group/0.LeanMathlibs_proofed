import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ResidueMapOfOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussPointNormAtResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.NormalizedBlowupIdealNorm
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt isDomain v_le_of_v_coeff_le_real exists_isPowerSeriesEval exists_lt_v_of_isPowerSeriesEval)

namespace ResidueFieldGaussNorm

theorem openMoveLiftsAtResidueField (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : OpenMoveLiftsAtResidueField kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m tt KV _ _ _ j F V Tv r₀ om yy R i q z ζ ζ'' hRi hqi hzo hζt hζR hmv
  classical
  have hInt : GaussNormWordLeSupOpenMoves.IsIntegralOnChart R z.1 := isIntegralOn_of_center hzo hζR
  obtain ⟨hzR, hζ''R, hco, x, ψ, hx, hψ, hev⟩ := hmv
  obtain ⟨ζ', hmv', ⟨P, hP, hζ'R⟩, hval⟩ := exists_openMove_of_eval Vp R q z.1 hInt.1 hInt.2 hco x ψ hx hψ
  have hInt' : GaussNormWordLeSupOpenMoves.IsIntegralOnChart R ζ' := GaussNormWordLeSupOpenMoves.IsIntegralOnChart.of_isOpenMove hmv'
  have hRζ' : R ≤ ζ'.R := hmv'.2.1
  have hRX : R ∈ yy.A.F.X := (yy.D.chart i).2 hRi
  have hAR : yy.D.A i ≤ R := by
    obtain ⟨P0, -, hP0⟩ := hRi
    rw [hP0]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt _ P0
  have hqT : q.τ yy.D.T = C yy.D.T := by
    rcases hqi with h | h <;> (rw [← h.1]; exact q.apply_radius)
  have hTA : yy.D.T ∈ R := hAR (yy.D.T_mem i)
  have hag : AgreeOn R ζ' ζ'' := by
    refine ⟨hRζ', hζ''R, fun f hf h1 h2 => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := hev f hf
    rw [hval ⟨f, hf⟩ h1, hc2 h2]
    congr 2
    ext d
    apply ExistsChartFormOfTiltPoint.inj
    rw [coeff_expansionSeries Vp R q z.1 hInt.1 hInt.2 hco ⟨f, hf⟩ d (hzR (hco f hf d)), hc1 d]
  have hsp : ζ'.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) := by rw [hζ'R]; exact locAt_mem_spec hRi hP
  have hζ'X : ζ'.R ∈ yy.A.F.X := (yy.D.chart i).2 hsp
  have hTz : z.1.η ⟨yy.D.T, hzR hTA⟩ ≠ 0 := by
    intro h0
    obtain ⟨hζX, h1π, -⟩ := hζt
    have hTζ : yy.D.T ∈ ζ.R := hζR.1 hTA
    have hv0 : ζ.v yy.D.T = 0 := by
      rw [hzo.2]; unfold TiltPoint.seminorm; rw [dif_pos (hzR hTA), h0]
      simp [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff Vp 0).2 rfl]
    have hpow : ∀ n, ζ.v (yy.D.T ^ (n + 1)) = 0 := by
      intro n
      induction n with
      | zero => simpa using hv0
      | succ n ih => rw [pow_succ, ζ.mul _ (pow_mem hTζ _) _ hTζ, hv0, mul_zero]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((yy.D.π_eq _ hζX).2 h1π)
    have ha' : (a : yy.A.K) * yy.D.T ^ yy.D.r₀ = 1 := ha
    have h1 := ζ.one
    rw [← ha', ζ.mul _ a.2 _ (pow_mem hTζ _)] at h1
    obtain ⟨n, hn⟩ : ∃ n, yy.D.r₀ = n + 1 := Nat.exists_eq_succ_of_ne_zero yy.D.r₀_pos.ne'
    rw [hn, hpow, mul_zero] at h1
    exact zero_ne_one h1
  have hTζ' : yy.D.T ∈ ζ'.R := hRζ' hTA
  have hTu : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn ζ'.R yy.D.T := by
    by_contra hn
    have h0 := (ζ'.ker ⟨_, hTζ'⟩).2 hn
    rw [residueMap_eq_of_isOpenMove_of_expansion_eq_C hmv' hTA hqT (hzR hTA) hTζ'] at h0
    exact hTz h0
  have h1π' : (1 : yy.A.K) ∈ yy.A.F.π ζ'.R := by
    obtain ⟨S, -, -, -, hS⟩ := yy.A.F.idl (yy.D.A i) (yy.D.chart i).1 (yy.D.chart i).2
    have hT' := (yy.D.π_eq _ hζ'X).1
    rw [hS _ hsp] at hT' ⊢
    have hinv : (yy.D.T ^ yy.D.r₀)⁻¹ ∈ ζ'.R := by rw [← inv_pow]; exact pow_mem hTu.2.2 _
    have e : (1 : yy.A.K) = (⟨_, hinv⟩ : ζ'.R) • yy.D.T ^ yy.D.r₀ := by
      rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ (pow_ne_zero _ hTu.2.1)).symm
    rw [e]; exact Submodule.smul_mem _ _ hT'
  let w := GaussNormWordLeSupOpenMoves.toSeminormPoint R ζ' hInt'
  have hw : LiesOverSeminormPoint ζ' w := GaussNormWordLeSupOpenMoves.liesOverSeminormPoint_toSeminormPoint R ζ' hInt'
  have hwc : w.HasCenterOn R := by
    refine ⟨hRζ', fun f hf => ⟨hInt'.seminorm_le_one hf, ?_⟩⟩
    rw [← (hζR.2 f hf).2]
    show ζ'.seminorm f < 1 ↔ ζ.v f < 1
    rw [hzo.2 f]
    unfold TiltPoint.seminorm
    rw [dif_pos (hRζ' hf), dif_pos (hzR hf)]
    have := fractionNorm_lt_one_iff_of_isOpenMove hmv' hf (hzR hf) (hRζ' hf)
    exact_mod_cast this
  obtain ⟨w0, ⟨-, -, R0, hR0, hc0⟩, hzw0⟩ := z.2
  have hζR0 : ζ.HasCenterOn R0 :=
    center_congr (hzw0.1.trans hzo.1.symm) (fun f => (hzw0.2 f).trans (hzo.2 f).symm) hc0
  have hRR0 : R = R0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.eq_of_hasCenter_of_mem yy.A.F.var hRX hR0.1 hζR hζR0
  have hRZ : R ∈ {R | R ∈ yy.A.F.X ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R} := by
    rw [hRR0]; exact hR0
  exact ⟨⟨ζ', w, ⟨hζ'X, h1π', R, hRZ, hwc⟩, hw⟩, w, hag, hw, ⟨hζ'X, h1π', R, hRX, hwc⟩, hwc⟩

end ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ResidueFieldGaussNorm in
theorem existsGaussPointNormLeAtResidueField_of_gaussPointExistsUnique (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique (k := kb)) (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties kb)
    (hCh : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties kb) (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb) : ExistsGaussPointNormLeOfMoveInvariantAtResidueField kb :=
  tiltGaussPointNormLeAt_of_moveLiftsAt kb hGaussPointExistsUnique hM hCh hB (openMoveLiftsAtResidueField kb)

theorem tiltGaussPointNormLe : TiltGaussPointNormLe.{u} :=
  tiltGaussPointNormLe_of_forall_at fun kb _ _ => existsGaussPointNormLeAtResidueField_of_gaussPointExistsUnique kb (TiltFrameReduction.tiltSideProperties kb).1 (TiltFrameReduction.tiltSideProperties kb).2.1 (TiltFrameReduction.tiltSideProperties kb).2.2.1 (TiltFrameReduction.tiltSideProperties kb).2.2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
