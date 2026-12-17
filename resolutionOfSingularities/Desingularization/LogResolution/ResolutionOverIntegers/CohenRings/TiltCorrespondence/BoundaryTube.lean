import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TubePointToTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftFormCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)
  {red₀ : Λ →+* kb} {e₀ : ℕ} {s₀ : Fin e₀ → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hLU : ExistsChartLiftOfUntiltPoint V Λ K kb Kb hB)
    (hBa : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm Λ K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R))
    {P : UntiltPoint V Λ K t} (hP : P.LiesOver w) : ∃ j, D.IsChartLift V P j := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  obtain ⟨-, hle, h1, h0, hlt⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_spec_and_v_lt_one_of_mem_boundaryTube hBa hVa hI T.F D.R _ hAX hg (D.πR).2 w hw
  have hsub : ∀ x : D.R, (x : K) ∈ P.R := fun x => hP.1 ▸ hle x.2
  refine hLU hAC T.red D P (T.compat D hD) hsub (fun x => ?_) ?_ ?_
  · rw [← hP.2]; exact h1 _ x.2
  · rw [← hP.2]; exact h0
  · rw [← hP.2]; exact hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_of_mem_boundaryTube (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (hChartFormOfTilt : ExistsChartFormOfTiltPoint V Λ K kb Kb)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm kb Kb} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb))
    {τP : TiltPoint V kb Kb} (hP : τP.LiesOver w) : ∃ τ, D.IsChartForm V τP τ := by
  obtain ⟨-, hAX, hg⟩ := T.chRb D hD
  obtain ⟨-, hle, h1, h0, hlt⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_spec_and_v_lt_one_of_mem_boundaryTube hB hVa hI T.Fb D.Rb _ hAX hg (D.πRb).2 w hw
  have hsub : ∀ x : D.Rb, (x : Kb) ∈ τP.R := fun x => hP.1 ▸ hle x.2
  exact hChartFormOfTilt T.red D τP (T.compat D hD) hsub (fun x => by rw [← hP.2]; exact h1 _ x.2)
    (by rw [← hP.2]; exact h0) (by rw [← hP.2]; exact hlt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hP : ValuativePointProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (h : D.IsChartLift V P j) :
    ∃ (P' : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), D.IsChartLift V P' j ∧ P'.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  obtain ⟨P', h', hspec⟩ := exists_isChartLift_support_mem_spec V D P j h
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P'
  have hpi := seminorm_uniformizer_of_isChartLift V D P' j h'
  refine ⟨P', w, h', hw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hB hVa hI hP T.F D.R _ hAX hg (D.πR).2 w
    (by rw [hw.1]; exact hspec) ?_ ?_ ?_⟩
  · intro f hf; rw [hw.2]; exact seminorm_affineRing_le_one_of_isChartLift V D P' j h' ⟨f, hf⟩
  · rw [hw.2, hpi.1]; exact hpi.2.1
  · rw [hw.2, hpi.1]; exact hpi.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartForm (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (hP : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {τP : TiltPoint V kb Kb} {τ : D.S →+* O} (h : D.IsChartForm V τP τ) :
    ∃ (τP' : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb), D.IsChartForm V τP' τ ∧ τP'.LiesOver w ∧
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb) := by
  obtain ⟨-, hAX, hg⟩ := T.chRb D hD
  obtain ⟨τP', h', hspec⟩ := exists_isChartForm_support_mem_spec V D τP τ h
  obtain ⟨w, hw⟩ := exists_liesOver_of_seminorm_le_one V τP' (seminorm_algebraMap_le_one_of_isChartForm V D τP' τ h')
  have htp : IsTiltPoint V D.C τ := h.2.1
  refine ⟨τP', w, h', hw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hB hVa hI hP T.Fb D.Rb _ hAX hg (D.πRb).2 w
    (by rw [hw.1]; exact hspec) ?_ ?_ ?_⟩
  · intro f hf
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
    rw [hw.2]
    exact (seminorm_tiltAffineRing_eq_of_isChartForm V D τP' τ h' ⟨f, hf⟩ s hs).le.trans (by exact_mod_cast V.le_one _)
  · rw [hw.2, seminorm_tiltUniformizer_of_isChartForm V D τP' τ h']
    exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
  · rw [hw.2, seminorm_tiltUniformizer_of_isChartForm V D τP' τ h']; exact_mod_cast htp.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_untiltPoint_liesOver_of_mem_boundaryTube (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p) (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm Λ K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R)) :
    ∃ P : UntiltPoint V Λ K t, P.LiesOver w := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  obtain ⟨-, hle, h1, -, hlt⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_spec_and_v_lt_one_of_mem_boundaryTube hB hVa hI T.F D.R _ hAX hg (D.πR).2 w hw
  obtain ⟨hwX, hπ, R, ⟨hRs, hRb⟩, hc⟩ := hw
  have hsmall : ∀ (x : K) (z : D.R), x = ((D.πR : D.R) : K) * (z : K) → w.v x < 1 := by
    intro x z hz
    rw [hz, w.mul _ (hle (D.πR).2) _ (hle z.2)]
    calc w.v _ * w.v _ ≤ w.v _ * 1 := mul_le_mul_of_nonneg_left (h1 _ z.2) (w.nonneg _)
      _ = _ := mul_one _
      _ < 1 := hlt
  obtain ⟨z, hz⟩ := exists_prime_eq_uniformizer_mul D
  have hDR : D.R ≤ R := (hB.spec_iff.1 hRs).2.1
  have hzR : ((z : D.R) : K) ∈ R := hDR z.2
  have hpR : ((p : ℕ) : K) ∈ pullback T.F.X T.F.π R := by
    rw [hg R hRs, hz]
    show _ ∈ ((Submodule.span R {((D.πR : D.R) : K)} : Submodule R K) : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨_, hzR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have hFp := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.residueChar_eq_of_natCast_mem_pullback T.F R (hAX hRs) hRb hpR
  have hwt : ∀ i, w.v (algebraMap Λ K (t i)) < 1 := fun i => by
    obtain ⟨zi, hzi⟩ := exists_param_eq_uniformizer_mul hBd D i
    exact hsmall _ zi hzi
  exact hOf K O V hAC hF1 jj T.F hFp w ⟨hwX, hπ, R, hAX hRs, hc⟩ (hsmall _ z hz) hwt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.tiltPoint_seminorm_nonneg (τP : TiltPoint V kb Kb) (b : Kb) : 0 ≤ τP.seminorm b := by
  unfold TiltPoint.seminorm; split_ifs <;> simp
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltPoint_seminorm_nonneg (P : UntiltPoint V Λ K t) (b : K) : 0 ≤ P.seminorm b := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_pow_wittVector {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (n : ℕ) :
    untiltNorm V ξ (x ^ n) = untiltNorm V ξ x ^ n := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction n with
  | zero => simpa using hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ n ih => rw [pow_succ, hN.2.1, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.boundaryTube_subset_of_tilt_spec_subset (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p) (hLU : ExistsChartLiftOfUntiltPoint V Λ K kb Kb hBd)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPk : ValuativePointProperties kb) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb}
    (hOC : T.OpensCorrespond O' Ob) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) (hsub : spec D.Rb ⊆ Ob) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) ⊆ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := by
  intro w hw
  obtain ⟨P, hP⟩ := exists_untiltPoint_liesOver_of_mem_boundaryTube V T hBd hAC hF1 hOf hB hVa hI hD hw
  obtain ⟨j, hj⟩ := exists_isChartLift_of_mem_boundaryTube V T hBd hAC hLU hB hVa hI hD hw hP
  obtain ⟨τP, τ, hτ, hcorr⟩ := exists_isChartForm_corresponds_of_isChartLift V hAC hEveryPointCorrespondsToTilt hTPt D P j hj
  obtain ⟨wb, hwb⟩ := exists_liesOver_of_seminorm_le_one V τP (seminorm_algebraMap_le_one_of_isChartForm V D τP τ hτ)
  obtain ⟨Rb, hRbs, hcb⟩ := hPk.cen_ex (A := D.Rb) (w := wb) (fun x hx => by rw [hwb.1]; exact hτ.1 ⟨x, hx⟩)
    (fun f hf => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
      rw [hwb.2]
      exact (seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ ⟨f, hf⟩ s hs).le.trans (by exact_mod_cast V.le_one _))
  obtain ⟨hwX, hπ, R, ⟨hRs, hRb⟩, hc⟩ := hw
  have hRO : R ∈ O' := (hOC.2.2 P τP R Rb ⟨D, hD, j, τ, hj, hτ, hcorr⟩ ⟨(T.chR D hD).2.1 hRs, w, hP, hc⟩
    ⟨(T.chRb D hD).2.1 hRbs, wb, hwb, hcb⟩).2 (hsub hRbs)
  exact ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.tiltBoundaryTube_subset_of_spec_subset (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hTP : ExistsTiltPointOfTubePoint V kb) (hChartFormOfTilt : ExistsChartFormOfTiltPoint V Λ K kb Kb)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (hPΛ : ValuativePointProperties Λ) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb}
    (hOC : T.OpensCorrespond O' Ob) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) (hsub : spec D.R ⊆ O') :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb) ⊆ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob := by
  intro wb hwb
  obtain ⟨hwX, hπ, Rb, ⟨hRbs, hRbb⟩, hcb⟩ := id hwb
  obtain ⟨τP, hov⟩ := hTP hAC hF1 Kb jj T.Fb wb ⟨hwX, hπ, Rb, (T.chRb D hD).2.1 hRbs, hcb⟩
    (fun a ha => localSeminorm_algebraMap_eq_one_of_ne_zero wb a ha)
  obtain ⟨τ, hτ⟩ := exists_isChartForm_of_mem_boundaryTube V T hB hVa hI hChartFormOfTilt hD hwb hov
  obtain ⟨P, j, hj, hcorr, -⟩ := exists_isChartLift_corresponds_of_isChartForm V hAC hBd hTL hTeichmullerLiftIsChartLift hCB hUL D τP τ hτ
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  obtain ⟨R, hRs, hc⟩ := hPΛ.cen_ex (A := D.R) (w := w) (fun x hx => by rw [hw.1]; exact hj.1 ⟨x, hx⟩)
    (fun f hf => by rw [hw.2]; exact seminorm_affineRing_le_one_of_isChartLift V D P j hj ⟨f, hf⟩)
  have hRbO : Rb ∈ Ob := (hOC.2.2 P τP R Rb ⟨D, hD, j, τ, hj, hτ, hcorr⟩ ⟨(T.chR D hD).2.1 hRs, w, hw, hc⟩
    ⟨(T.chRb D hD).2.1 hRbs, wb, hov, hcb⟩).1 (hsub hRs)
  exact ⟨hwX, hπ, Rb, ⟨hRbO, hRbb⟩, hcb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.boundaryMonomial_pow_le_and_pos_of_isChartForm (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hGb : ∀ P τP, T.Corresponds P τP → Gb τP = G P) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {τP : TiltPoint V kb Kb} {τ : D.S →+* O}
    (h : D.IsChartForm V τP τ) : (V.v (boundaryMonomialAt D.C τ) : ℝ) ^ M ≤ Gb τP ∧ 0 < Gb τP := by
  obtain ⟨P, j, hj, hcorr, hr⟩ := exists_isChartLift_corresponds_of_isChartForm V hAC hBd hTL hTeichmullerLiftIsChartLift hCB hUL D τP τ h
  have h1 := (hPi P _ ⟨D, hD, j, hj, rfl⟩).1
  rw [hGb P τP ⟨D, hD, j, τ, hj, h, hcorr⟩]
  rw [hr] at h1
  refine ⟨h1, lt_of_lt_of_le (pow_pos ?_ M) h1⟩
  have htp : IsTiltPoint V D.C τ := h.2.1
  exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.uniformizer_pow_le_and_pos_of_isChartLift (G : UntiltPoint V Λ K t → ℝ) (M : ℕ) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O}
    (h : D.IsChartLift V P j) : P.seminorm ((D.πR : D.R) : K) ^ M ≤ G P ∧ 0 < G P := by
  have hpi := seminorm_uniformizer_of_isChartLift V D P j h
  have h1 := (hPi P _ ⟨D, hD, j, h, rfl⟩).1
  rw [hpi.1]
  exact ⟨h1, lt_of_lt_of_le (pow_pos hpi.2.1 M) h1⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
