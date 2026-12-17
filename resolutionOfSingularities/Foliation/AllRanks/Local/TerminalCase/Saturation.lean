import Foliation.AllRanks.Local.TerminalCase.SimplicityReduction
import Foliation.AllRanks.Local.Slicing.DerivationsFractionField
import Foliation.Curves.GlobalStep.KrullDomainOfNormal
import Foliation.Curves.LocalToGlobal.RegularParameterNotDivides
import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists TowerCharts Foliation.Statement RationalCharts
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Helpers

variable {k' E' : Type*} [Field k'] [Field E'] [Algebra k' E']

theorem derivation_sum_smul_apply_field {s : ℕ} (c : Fin s → E') (X : Fin s → Derivation k' E' E') (g : E') :
    (∑ j, c j • X j) g = ∑ j, c j * X j g := by
  classical
  have : ∀ (t : Finset (Fin s)), (∑ j ∈ t, c j • X j) g = ∑ j ∈ t, c j * X j g := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl
  exact this _

def InLocalization (R : Subalgebra k' E') (P : Ideal R) (y : E') : Prop := ∃ s : R, s ∉ P ∧ (s : E') * y ∈ R

end Helpers

def CoeffsInLocalizationAtHeightOne : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart → ∀ c : Fin TS.ρ → E,
      (∑ j, c j • TS.frameDeriv j) ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) →
      ∀ P : Ideal CS.finalChart, P.IsPrime → P.height = 1 → (∀ i, toSubalgebraOrZero CS.finalChart (S.chartMonomialCoord CS.chart i) ∉ P) →
      ∀ j, InLocalization CS.finalChart P (c j)

theorem toSubalgebraOrZero_of_mem {H : Subalgebra k E} {z : E} (hz : z ∈ H) : toSubalgebraOrZero H z = ⟨z, hz⟩ := by
  unfold toSubalgebraOrZero; rw [dif_pos hz]

theorem one_le_frame_r {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) : 1 ≤ S.frame.valueRank :=
  (allStatements_of_std S.residueField S.frame hS.frame_standard).2.2.2.2.2.2.2.2.2.1.2.2.1

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem saturation_of_inputs (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hP6 : FrameSpanIsSG (k := k) (Ω := Ω) (E := E))
    (hR4 : SaturationAlongBoundary (k := k) (Ω := Ω) (E := E)) (hS2 : CoeffsInLocalizationAtHeightOne (k := k) (Ω := Ω) (E := E)) :
    FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS CS hCS
  have hS : S.IsStandardRings := hTS.isStdG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hm := hCS.meetsRules.1
  have hc : CS.chart.IsTowerChart := hm.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hMG
  obtain ⟨hreg, hspan, -⟩ := isRegularLocalRing_span_chartParam hS hP hc hM
  have hdim := (hP.b2D5 CS.chart hc (TS.chartExponents CS.completionExponent) hM).2.2.1.2.2
  haveI : IsRegularLocalRing CS.finalChart := hreg
  haveI : IsIntegrallyClosed CS.finalChart := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hspan' : Ideal.span (Set.range fun q => (⟨chartParam S CS.chart (TS.chartExponents CS.completionExponent) q, chartParam_mem hS hP hc (TS.chartExponents CS.completionExponent) q⟩ : CS.finalChart)) =
      maximalIdeal CS.finalChart := hspan
  have hdim0 : ringKrullDim CS.finalChart = _ := hdim
  have hAR : S.affineRing ≤ CS.finalChart := A_le_towerRing hS hP hCS.ruleList_spec.1 hMG hm
  obtain ⟨hindE, hmemj, -⟩ := hL9 S Ξ TS hTS CS hCS
  have hLam : ∀ j, TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) := fun j => (hmemj j).2
  set D : Fin TS.ρ → Derivation k (CS.finalChart) (CS.finalChart) :=
    fun j => restrictDerivationSubalgebra (CS.finalChart) (TS.frameDeriv j) (hLam j).1 with hDdef
  have hTT : CS.frameSpan = Submodule.span (CS.finalChart) (Set.range D) := by
    unfold TerminalChartData.frameSpan
    congr 1
    ext V
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Derivation.ext fun s => Subtype.ext (hj s).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, fun s => rfl⟩

  haveI : CharZero k := hS.charZero
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  have hvan : ∀ c : Fin TS.ρ → E, (∀ s ∈ CS.finalChart, ∑ j, c j * TS.frameDeriv j s = 0) → ∀ j, c j = 0 := by
    intro c hc0
    have h0 : (∑ j, c j • TS.frameDeriv j) = 0 :=
      Slicing.derivation_eq_zero_of_vanish_on_subalgebra S.functionField S.affineRing hS.affineRing_fraction _ fun s hs => by
        rw [derivation_sum_smul_apply_field]; exact hc0 s (hAR hs)
    exact (Fintype.linearIndependent_iff.1 hindE) c h0

  have hbd : ∀ q, ∃ x ∈ S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent), ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E) = x := by
    rintro (i | i)
    · refine ⟨S.chartMonomialCoord CS.chart i, Or.inl ⟨i, rfl⟩, ?_⟩
      show ((toSubalgebraOrZero _ (S.chartMonomialCoord CS.chart i) : CS.finalChart) : E) = _
      rw [toSubalgebraOrZero_of_mem (H := CS.finalChart) (CodimOne.CurvesInputs.chartMonomialCoord_mem_R hP.b2L1 hS hP.c1L7 hc (TS.chartExponents CS.completionExponent) i)]
    · have hi : (i : ℕ) < S.dim := lt_of_lt_of_le i.2 hS.numRoots_le
      refine ⟨S.scaledParam (TS.chartExponents CS.completionExponent) ⟨i, hi⟩, Or.inr ⟨⟨i, hi⟩, i.2, rfl⟩, ?_⟩
      show ((toSubalgebraOrZero _ (scaledBoundaryNat S (TS.chartExponents CS.completionExponent) i) : CS.finalChart) : E) = _
      have hom : scaledBoundaryNat S (TS.chartExponents CS.completionExponent) i = S.scaledParam (TS.chartExponents CS.completionExponent) ⟨i, hi⟩ := by unfold scaledBoundaryNat; rw [dif_pos hi]
      rw [hom, toSubalgebraOrZero_of_mem (H := CS.finalChart) (CodimOne.CurvesInputs.omega_mem_R' CS.chart (TS.chartExponents CS.completionExponent) _)]
  have hbd' : ∀ x ∈ S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent), ∃ q, ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E) = x := by
    rintro x (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨.inl i, by
        show ((toSubalgebraOrZero _ (S.chartMonomialCoord CS.chart i) : CS.finalChart) : E) = _
        rw [toSubalgebraOrZero_of_mem (H := CS.finalChart) (CodimOne.CurvesInputs.chartMonomialCoord_mem_R hP.b2L1 hS hP.c1L7 hc (TS.chartExponents CS.completionExponent) i)]⟩
    · refine ⟨.inr ⟨i, hi⟩, ?_⟩
      have hom : scaledBoundaryNat S (TS.chartExponents CS.completionExponent) (i : ℕ) = S.scaledParam (TS.chartExponents CS.completionExponent) i := by
        unfold scaledBoundaryNat; rw [dif_pos i.2]
      show ((toSubalgebraOrZero _ (scaledBoundaryNat S (TS.chartExponents CS.completionExponent) (i : ℕ)) : CS.finalChart) : E) = _
      rw [hom, toSubalgebraOrZero_of_mem (H := CS.finalChart) (CodimOne.CurvesInputs.omega_mem_R' CS.chart (TS.chartExponents CS.completionExponent) _)]

  have hDlog : ∀ j, D j ∈ CodimOne.PowerSeries.logDerivations k (CS.finalChart) (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) := by
    intro j q
    obtain ⟨x, hx, hxe⟩ := hbd q
    obtain ⟨g, hg, hge⟩ := (hLam j).2 x hx
    refine Ideal.mem_span_singleton'.2 ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    show g * ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E) = TS.frameDeriv j ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E)
    rw [hxe, hge, mul_comm]
  have hDfe : ∀ j, D j ∈ foliationOn S.functionField TS.foliation (CS.finalChart) := fun j => ⟨TS.frameDeriv j, (hmemj j).1, fun s => rfl⟩
  have hle1 : CS.frameSpan ≤ logFoliationOn S.functionField TS.foliation CS.finalChart (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) := by
    rw [hTT]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_inf.2 ⟨hDlog j, hDfe j⟩

  have hprm_max : ∀ q, (⟨chartParam S CS.chart (TS.chartExponents CS.completionExponent) q, chartParam_mem hS hP hc (TS.chartExponents CS.completionExponent) q⟩ : CS.finalChart) ∈ maximalIdeal _ :=
    fun q => hspan' ▸ Ideal.subset_span ⟨q, rfl⟩
  have hcardP : Fintype.card (ChartParamIndex S) = S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim := by
    simp only [ChartParamIndex, Fintype.card_sum, Fintype.card_fin]; ring
  have hdim' : ringKrullDim (CS.finalChart) = (Fintype.card (ChartParamIndex S) : WithBot ℕ∞) := by
    rw [hdim0, hcardP]
  have hli := linearIndependent_cotangent_of_regularParams
    (fun q => (⟨chartParam S CS.chart (TS.chartExponents CS.completionExponent) q, chartParam_mem hS hP hc (TS.chartExponents CS.completionExponent) q⟩ : CS.finalChart)) hspan' hdim' hprm_max
  have hxmem : ∀ i, S.chartMonomialCoord CS.chart i ∈ CS.finalChart := fun i => CodimOne.CurvesInputs.chartMonomialCoord_mem_R hP.b2L1 hS hP.c1L7 hc (TS.chartExponents CS.completionExponent) i
  have hprime : ∀ i, Prime (toSubalgebraOrZero (CS.finalChart) (S.chartMonomialCoord CS.chart i)) := by
    intro i
    have h1 := IsRegularLocalRing.isPrime_span_singleton _ hprm_max hli (Sum.inl i)
    have hne : toSubalgebraOrZero (CS.finalChart) (S.chartMonomialCoord CS.chart i) ≠ 0 := by
      rw [toSubalgebraOrZero_of_mem (hxmem i)]
      intro h
      exact RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (hc.isBaseChart.exponent_mem i) (congrArg Subtype.val h)
    rw [← Ideal.span_singleton_prime hne]
    rw [toSubalgebraOrZero_of_mem (hxmem i)]
    exact h1

  have hcomb : ∀ (V : Derivation k (CS.finalChart) (CS.finalChart)) (s : CS.finalChart), s • V ∈ CS.frameSpan →
      ∃ r : Fin TS.ρ → CS.finalChart, ∀ y : CS.finalChart,
        (s : E) * ((V y : CS.finalChart) : E) = ∑ j, (r j : E) * TS.frameDeriv j y := by
    intro V s hs
    rw [hTT] at hs
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
    refine ⟨r, fun y => ?_⟩
    have h1 := congrArg (fun W : Derivation k (CS.finalChart) (CS.finalChart) => ((W y : CS.finalChart) : E)) hr
    simp only [derivation_sum_smul_apply_ring, Derivation.smul_apply, smul_eq_mul] at h1
    push_cast at h1
    exact h1.symm

  have hle2 : logFoliationOn S.functionField TS.foliation CS.finalChart (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) ≤ CS.frameSpan := by
    intro V hV
    have hVlog : V ∈ CodimOne.PowerSeries.logDerivations k (CS.finalChart) (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) := (Submodule.mem_inf.1 hV).1
    let i0 : Fin S.frame.valueRank := ⟨0, one_le_frame_r hS⟩
    obtain ⟨s0, hs0, hs0V⟩ := hR4 S Ξ TS hTS CS hCS i0 V hV
    obtain ⟨r, hr⟩ := hcomb V s0 hs0V
    have hs0ne : (s0 : E) ≠ 0 := fun h => hs0 (by
      rw [show s0 = 0 from Subtype.ext h]; exact zero_mem _)
    set cc : Fin TS.ρ → E := fun j => (r j : E) / s0 with hccdef
    have hVR : ∀ y : CS.finalChart, ((V y : CS.finalChart) : E) = ∑ j, cc j * TS.frameDeriv j y := by
      intro y
      have h2 : ∑ j, cc j * TS.frameDeriv j y = (∑ j, (r j : E) * TS.frameDeriv j y) / s0 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hccdef]; ring
      rw [h2, ← hr y, mul_div_cancel_left₀ _ hs0ne]

    haveI : IsNoetherianRing (CS.finalChart).toSubring := inferInstanceAs (IsNoetherianRing (CS.finalChart))
    haveI : IsIntegrallyClosed (CS.finalChart).toSubring := inferInstanceAs (IsIntegrallyClosed (CS.finalChart))
    have hcR : ∀ j, cc j ∈ CS.finalChart := by
      intro j
      refine (Curves.GlobalStep.krullHeightOneDVRIntersection E (CS.finalChart).toSubring).2 (cc j) ?_ ?_
      · refine ⟨show (CS.finalChart).toSubring from r j, show (CS.finalChart).toSubring from s0, ?_, ?_⟩
        · intro h; exact hs0ne (congrArg Subtype.val h)
        · show (r j : E) / s0 * s0 = r j
          field_simp
      · intro P hPp hP1
        by_cases hx : ∃ i, toSubalgebraOrZero (CS.finalChart) (S.chartMonomialCoord CS.chart i) ∈ (show Ideal (CS.finalChart) from P)
        ·
          obtain ⟨i, hi⟩ := hx
          haveI : (show Ideal (CS.finalChart) from P).IsPrime := hPp
          have hPeq := Ideal.eq_span_singleton_of_height_eq_one (p := (show Ideal (CS.finalChart) from P))
            hP1 hi (hprime i)
          obtain ⟨s, hs, hsV⟩ := hR4 S Ξ TS hTS CS hCS i V hV
          obtain ⟨r', hr'⟩ := hcomb V s hsV
          have hz := hvan (fun j => (s : E) * cc j - r' j) (fun y hy => by
            have e1 := hVR ⟨y, hy⟩
            have e2 := hr' ⟨y, hy⟩
            have e3 : ∑ j, ((s : E) * cc j - r' j) * TS.frameDeriv j y =
                (s : E) * ∑ j, cc j * TS.frameDeriv j y - ∑ j, (r' j : E) * TS.frameDeriv j y := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [e3, ← e1]
            exact sub_eq_zero.2 (e2.trans rfl))
          refine ⟨show (CS.finalChart).toSubring from r' j, show (CS.finalChart).toSubring from s, ?_, ?_⟩
          · show s ∉ (show Ideal (CS.finalChart) from P)
            rw [hPeq]; exact hs
          · show cc j * s = r' j
            have := hz j
            rw [mul_comm]; exact sub_eq_zero.1 this
        ·
          push Not at hx
          have hΘ : (∑ j, cc j • TS.frameDeriv j) ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) := by
            refine ⟨fun s hs => ?_, fun x hx' => ?_⟩
            · rw [derivation_sum_smul_apply_field, ← hVR ⟨s, hs⟩]; exact (V ⟨s, hs⟩).2
            · obtain ⟨q, hq⟩ := hbd' x hx'
              obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hVlog q)
              refine ⟨a, a.2, ?_⟩
              have e1 : ((V (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) : CS.finalChart) : E) =
                  ∑ j, cc j * TS.frameDeriv j ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E) := hVR _
              have e2 : ((V (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) : CS.finalChart) : E) =
                  ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : CS.finalChart) : E) * (a : E) := by
                rw [← ha]; exact mul_comm _ _
              rw [derivation_sum_smul_apply_field, ← hq]
              exact e1.symm.trans e2
          obtain ⟨t, ht, ht'⟩ := hS2 S Ξ TS hTS CS hCS cc hΘ (show Ideal (CS.finalChart) from P) hPp hP1 hx j
          exact ⟨show (CS.finalChart).toSubring from ⟨_, ht'⟩, show (CS.finalChart).toSubring from t, ht,
            by show cc j * t = t * cc j; ring⟩
    rw [hTT]
    have hVeq : V = ∑ j, (⟨cc j, hcR j⟩ : CS.finalChart) • D j := by
      refine Derivation.ext fun y => Subtype.ext ?_
      rw [hVR y, derivation_sum_smul_apply_ring]
      push_cast
      rfl
    rw [hVeq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hEq : logFoliationOn S.functionField TS.foliation CS.finalChart (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) = CS.frameSpan := le_antisymm hle2 hle1
  refine ⟨hEq, ?_⟩
  obtain ⟨hloc, hSG⟩ := hP6 S Ξ TS hTS CS hCS
  have hliD : LinearIndependent (CS.finalChart) D := by
    rw [Fintype.linearIndependent_iff]
    intro b hb j
    have hz := hvan (fun j => (b j : E)) (fun s hs => by
      have h1 := congrArg (fun W : Derivation k (CS.finalChart) (CS.finalChart) =>
        ((W ⟨s, hs⟩ : CS.finalChart) : E)) hb
      simp only [derivation_sum_smul_apply_ring, Derivation.zero_apply, ZeroMemClass.coe_zero] at h1
      rw [← h1]; push_cast; rfl)
    exact Subtype.ext (hz j)
  unfold IsFreeStronglyGoodAt
  rw [hEq]
  refine ⟨hloc, ?_, ?_, hSG⟩
  · rw [hTT]; exact Module.Free.of_basis (Module.Basis.span hliD)
  · rw [hTT]; exact Module.Finite.span_of_finite _ (Set.finite_range D)

end Foliation.AllRanks.Local.TerminalCase
