import Foliation.AllRanks.Local.TerminalCase.TaylorMapTransfersFoliation
import Foliation.AllRanks.Local.TerminalCase.ChartResidueFieldFiniteness
import Foliation.AllRanks.Local.TerminalCase.SaturationAlongBoundaryInputs
import Foliation.AllRanks.Local.TerminalCase.SimplicityReduction
import Foliation.AllRanks.Local.Slicing.DerivationsFractionField
import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists TowerCharts Statement.RationalCharts

set_option linter.style.haveILetI false

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Hens

variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem chartVariable_mem_R (hS : S.IsStandardRings) (hc : c.IsTowerChart) (v : CodimOne.CurvesInputs.ChartVariableIndex S) : CodimOne.CurvesInputs.chartVariables S c M v ∈ S.chartScaledHenselization c M := by
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  rcases v with i | p | i
  · exact chartMonomialCoord_mem_towerRing hS hP.c1L7 hc i
  · exact up_u_mem_towerRing hS hP.c1L7 hc p
  · exact CodimOne.CurvesInputs.omega_mem_R' c M i

noncomputable def chartVariablesInR (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : CodimOne.CurvesInputs.ChartVariableIndex S → S.chartScaledHenselization c M :=
  fun v => toSubalgebraOrZero (S.chartScaledHenselization c M) (CodimOne.CurvesInputs.chartVariables S c M v)

theorem isHensOrigin_chartVariables (hS : S.IsStandardRings) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    IsHenselizationAtOrigin (chartResidueField S c) (S.chartScaledHenselization c M) (chartVariablesInR S c M) := by
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have := hS.charZero
  have hc : c.IsTowerChart := hm.1
  obtain ⟨hhen, hmax⟩ := towerRing_isHenselianLocalAt_Pw hS hP hM hm
  have hlR : IsLocalRing (S.chartScaledHenselization c M) := hhen.toIsLocalRing
  have hvals : ∀ v, ((chartVariablesInR S c M v : S.chartScaledHenselization c M) : E) = CodimOne.CurvesInputs.chartVariables S c M v := fun v => coe_toSubalgebraOrZero (chartVariable_mem_R hS hc v)
  obtain ⟨V, hRV, hdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating (S.chartScaledHenselization c M)
  have hind : AlgebraicIndependent (chartResidueField S c) (fun v => ((chartVariablesInR S c M v : S.chartScaledHenselization c M) : E)) := by
    have e1 : (fun v => ((chartVariablesInR S c M v : S.chartScaledHenselization c M) : E)) = CodimOne.CurvesInputs.chartVariables S c M := funext hvals
    rw [e1]
    exact algebraicIndependent_vars_over_adjoin_up_kap hS hP hc hM
  refine isHenselizationAtOrigin_of_le_henselization hS.isAlgClosed (chartVariablesInR S c M) hhen ?_ ?_ hind V hRV hdom htriv ?_
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := exists_up_eq_of_mem_adjoin_up_kap hS hP hc z hz
    exact CodimOne.CurvesInputs.up_mem_R hP.b2L1 hS hP.c1L7 hc M (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap ha)
  · intro v
    refine (hmax _).2 ?_
    show ‖S.residueEval ((chartVariablesInR S c M v : S.chartScaledHenselization c M) : E)‖ < 1
    rw [hvals v]
    exact (CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS hP.c1L7 hc hM _).2
  · intro hK1 hx h21
    refine towerRing_le_of_henselianLocal hS hP hM hm _ h21 (fun z => ?_) (fun a ha => ?_) (fun w => ?_)
    · exact (Slicing.mem_maximalIdeal_hensLocalPolyAtOrigin_iff z).trans
        ((Slicing.mem_maximalIdeal_iff_valuation_lt_one V hRV hdom ⟨z, h21 z.2⟩).symm.trans (hmax _))
    · exact Slicing.mem_hensLocalPolyAtOrigin_of_mem_coeffField (IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩)
    · rw [← hvals w]
      exact Slicing.var_mem_hensLocalPolyAtOrigin w

end Hens

section Bridge

variable {κ : IntermediateField k E} {R : Subalgebra k E}

def subfieldInclusionHom (hk : ∀ c ∈ κ, c ∈ R) : κ →+* R where
  toFun c := ⟨c, hk c c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

@[instance_reducible] def subfieldAlgebra (hk : ∀ c ∈ κ, c ∈ R) : Algebra κ R := (subfieldInclusionHom hk).toAlgebra

theorem isHenselizationAtOrigin_of_isHenselizationAtOrigin {V : Type*} {y : V → R} (hH : IsHenselizationAtOrigin κ R y) (hk : ∀ c ∈ κ, c ∈ R) :
    @CodimOne.Local.Statement.IsHenselizationAtOrigin κ R _ _ (subfieldAlgebra hk) V y := by
  letI := subfieldAlgebra hk
  obtain ⟨-, hHL, hy, hspan, hUP⟩ := hH
  refine ⟨hHL, hy, hspan, ?_⟩
  intro B _ _ _ b hb
  obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
  refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
  intro ψ' hψ'
  have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
    have e : (⟨(c : E), h⟩ : R) = algebraMap κ R c := Subtype.ext rfl
    rw [e]; exact ψ'.commutes c, hψ'⟩
  ext z; exact congrArg (fun g : R →+* B => g z) this

end Bridge

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem taylorTransfer_of (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hP6 : FrameSpanIsSG (k := k) (Ω := Ω) (E := E))
    (hFin : ChartResidueFieldFinite (k := k) (Ω := Ω) (E := E)) : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS CS hCS i
  have hS : S.IsStandardRings := hTS.isStdG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  haveI : CharZero k := hS.charZero
  have hm := hCS.meetsRules.1
  have hc : CS.chart.IsTowerChart := hm.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup

  have hHO := isHensOrigin_chartVariables hS hMG hm
  have hk : ∀ c ∈ chartResidueField S CS.chart, c ∈ CS.finalChart := hHO.1
  letI : Algebra (chartResidueField S CS.chart) CS.finalChart := subfieldAlgebra hk
  haveI : IsScalarTower k (chartResidueField S CS.chart) CS.finalChart := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  let y : CodimOne.CurvesInputs.ChartVariableIndex S → CS.finalChart := chartVariablesInR S CS.chart (TS.chartExponents CS.completionExponent)
  have hH : CodimOne.Local.Statement.IsHenselizationAtOrigin (chartResidueField S CS.chart) CS.finalChart y := isHenselizationAtOrigin_of_isHenselizationAtOrigin hHO hk

  have htt : AlgebraicIndependent k (chartTranscendenceBasis hc) := by
    have h := CodimOne.CurvesInputs.algebraicIndependent_chartVariables_transcendentalCoordLifts_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hMG
    have h2 : AlgebraicIndependent k (CodimOne.CurvesInputs.transcendentalCoordLifts S) := h.comp Sum.inr Sum.inr_injective
    exact AlgebraicIndependent.of_comp (chartResidueField S CS.chart).val h2
  haveI : FiniteDimensional (transcendenceSubfield k (chartTranscendenceBasis hc)) (chartResidueField S CS.chart) := hFin S hS CS.chart hc

  obtain ⟨hindE, hmemj, hbrE⟩ := hL9 S Ξ TS hTS CS hCS
  have hLam : ∀ j, TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) := fun j => (hmemj j).2
  set D : Fin TS.ρ → Derivation k CS.finalChart CS.finalChart := fun j => restrictDerivationSubalgebra CS.finalChart (TS.frameDeriv j) (hLam j).1 with hDdef
  have hDapp : ∀ j (z : CS.finalChart), ((D j z : CS.finalChart) : E) = TS.frameDeriv j z := fun j z => rfl
  have hTT : CS.frameSpan = Submodule.span CS.finalChart (Set.range D) := by
    unfold TerminalChartData.frameSpan
    congr 1
    ext V
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Derivation.ext fun s => Subtype.ext (hj s).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, fun s => rfl⟩
  have hAR : S.affineRing ≤ CS.finalChart := A_le_towerRing hS hP hCS.ruleList_spec.1 hMG hm
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  have hli : LinearIndependent CS.finalChart D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 j
    have h0 : (∑ l, ((c l : CS.finalChart) : E) • TS.frameDeriv l) = 0 :=
      Slicing.derivation_eq_zero_of_vanish_on_subalgebra S.functionField S.affineRing hS.affineRing_fraction _ fun s hs => by
        have := congrArg (fun D' : Derivation k CS.finalChart CS.finalChart => ((D' ⟨s, hAR hs⟩ : CS.finalChart) : E)) hc0
        simp only [CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply,
          ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at this
        rw [CodimOne.PowerSeries.derivation_sum_apply]
        simpa [Derivation.smul_apply, smul_eq_mul, hDapp] using this
    exact Subtype.ext ((Fintype.linearIndependent_iff.1 hindE) (fun l => ((c l : CS.finalChart) : E)) h0 j)
  have hbr : ∀ a b, ∃ c : Fin TS.ρ → CS.finalChart, ⁅D a, D b⁆ = ∑ l, c l • D l := by
    intro a b
    obtain ⟨c, hcR, hce⟩ := hbrE a b
    refine ⟨fun l => ⟨c l, hcR l⟩, Derivation.ext fun z => Subtype.ext ?_⟩
    have e1 : ((⁅D a, D b⁆ z : CS.finalChart) : E) = ⁅TS.frameDeriv a, TS.frameDeriv b⁆ (z : E) := by
      rw [Derivation.commutator_apply, Derivation.commutator_apply]; rfl
    rw [e1, hce, CodimOne.PowerSeries.derivation_sum_apply, CodimOne.PowerSeries.derivation_sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]
    rfl
  obtain ⟨hloc, hSG0⟩ := hP6 S Ξ TS hTS CS hCS
  rw [hTT] at hSG0

  have hr : S.numRoots ≤ S.dim := hS.numRoots_le
  let bvV : Fin S.frame.valueRank ⊕ Fin S.numRoots → CodimOne.CurvesInputs.ChartVariableIndex S :=
    Sum.elim (fun i => Sum.inl i) (fun i => Sum.inr (Sum.inr ⟨i, lt_of_lt_of_le i.2 hr⟩))
  have hbvV : ∀ q, chartVariablesInR S CS.chart (TS.chartExponents CS.completionExponent) (bvV q) = Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q := by
    rintro (i | i)
    · rfl
    · show toSubalgebraOrZero _ (S.scaledParam (TS.chartExponents CS.completionExponent) _) = toSubalgebraOrZero _ (scaledBoundaryNat S (TS.chartExponents CS.completionExponent) i)
      rw [scaledBoundaryNat_eq_omega]
  let B0 : Finset (CodimOne.CurvesInputs.ChartVariableIndex S) := Finset.univ.image bvV
  have hlog : ∀ j, ∀ b ∈ B0, ∃ g : CS.finalChart, D j (y b) = y b * g := by
    intro j b hb
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hb
    have hbd : ((chartVariablesInR S CS.chart (TS.chartExponents CS.completionExponent) (bvV q) : CS.finalChart) : E) ∈ S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent) := by
      rw [show ((chartVariablesInR S CS.chart (TS.chartExponents CS.completionExponent) (bvV q) : CS.finalChart) : E) = CodimOne.CurvesInputs.chartVariables S CS.chart (TS.chartExponents CS.completionExponent) (bvV q) from
        coe_toSubalgebraOrZero (chartVariable_mem_R hS hc _)]
      rcases q with i | i
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨⟨i, lt_of_lt_of_le i.2 hr⟩, i.2, rfl⟩
    obtain ⟨g, hgR, hg⟩ := (hLam j).2 _ hbd
    refine ⟨⟨g, hgR⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul]
    exact hg
  haveI : CharZero (chartResidueField S CS.chart) := charZero_of_injective_algebraMap (algebraMap k (chartResidueField S CS.chart)).injective
  obtain ⟨Ps, δh, hPs, hδh, hFree, hBasis, hSGh, hfaith⟩ :=
    taylorMap_transfers_free_involutive_isStronglyGood (K := AlgebraicClosure (chartResidueField S CS.chart)) hH htt D hli hbr hSG0 B0 hlog
  haveI : CharZero (AlgebraicClosure (chartResidueField S CS.chart)) :=
    charZero_of_injective_algebraMap (algebraMap (chartResidueField S CS.chart) (AlgebraicClosure (chartResidueField S CS.chart))).injective
  refine ⟨AlgebraicClosure (chartResidueField S CS.chart), inferInstance, inferInstance, inferInstance,
    CodimOne.CurvesInputs.ChartVariableIndex S ⊕ Fin S.frame.residueTrdeg, inferInstance, inferInstance, B0.map ⟨Sum.inl, Sum.inl_injective⟩, Ps,
    fun q => Sum.inl (bvV q), δh, fun q => ?_, ?_, ?_, fun v => ?_, fun j z w hzw => ?_, hFree, hBasis, hSGh,
    fun z hz => ?_⟩
  · rw [← hbvV, hPs.map_y]
  · exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨q, rfl⟩
  · rcases v with w | q
    · exact ⟨chartVariablesInR S CS.chart (TS.chartExponents CS.completionExponent) w, 0, by rw [hPs.map_y, map_zero, add_zero]⟩
    · refine ⟨algebraMap (chartResidueField S CS.chart) CS.finalChart (chartTranscendenceBasis hc q), -(algebraMap (chartResidueField S CS.chart) _ (chartTranscendenceBasis hc q)), ?_⟩
      rw [hPs.map_transcendence, map_neg]
      ring
  · rw [hδh]
    congr 1
    exact Subtype.ext hzw.symm
  · exact hfaith z (Sum.inl i) hz

end Foliation.AllRanks.Local.TerminalCase
