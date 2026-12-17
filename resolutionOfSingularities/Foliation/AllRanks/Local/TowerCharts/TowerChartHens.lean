import Foliation.AllRanks.Local.TowerCharts.TowerChartHensVariables

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem towerChart_isHenselizationAtOrigin (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (D : Statement.RationalCharts.UniformizationData k Ω E) (hD : SameTowerData S D)
    {L : TowerChartList S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ)
    (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ) (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ)
    (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ) (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    Statement.RationalCharts.IsHenselizationAtOrigin (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).κ
      (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).R (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars := by
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have := hS.charZero
  have hc : c.IsTowerChart := hm.1
  have hr : S.numRoots ≤ S.dim := hS.numRoots_le
  have hDr : D.numBoundary = S.numRoots := hD.r'_eq
  obtain ⟨hhen, hmax⟩ := towerRing_isHenselianLocalAt_Pw hS hP hM hm
  have hlR : IsLocalRing (S.chartScaledHenselization c M) := hhen.toIsLocalRing
  have hvals := towerChart_vars_eq hS hP hc hr hDr eps mp qx nexp rh je e P
  obtain ⟨V, hRV, hdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating (S.chartScaledHenselization c M)
  have hind : AlgebraicIndependent (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).κ
      (fun v => (((towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars v : S.chartScaledHenselization c M) : E)) := by
    have e1 : (fun v => (((towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars v : S.chartScaledHenselization c M) : E)) =
        CodimOne.CurvesInputs.chartVariables S c M ∘ chartVarIdxToVarIdx S D hr hDr := funext hvals
    rw [e1]
    exact (algebraicIndependent_vars_over_adjoin_up_kap hS hP hc hM).comp _ (chartVarIdxToVarIdx_injective hr hDr)
  refine isHenselizationAtOrigin_of_le_henselization hS.isAlgClosed (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars hhen ?_ ?_ hind V hRV hdom
    htriv ?_
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := exists_up_eq_of_mem_adjoin_up_kap hS hP hc z hz
    exact CodimOne.CurvesInputs.up_mem_R hP.b2L1 hS hP.c1L7 hc M (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap ha)
  · intro v
    refine (hmax _).2 ?_
    show ‖S.residueEval (((towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars v : S.chartScaledHenselization c M) : E)‖ < 1
    rw [hvals v]
    exact (CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS hP.c1L7 hc hM _).2
  · intro hK1 hx h21
    refine towerRing_le_of_henselianLocal hS hP hM hm _ h21 (fun z => ?_) (fun a ha => ?_) (fun w => ?_)
    · exact (Slicing.mem_maximalIdeal_hensLocalPolyAtOrigin_iff z).trans
        ((Slicing.mem_maximalIdeal_iff_valuation_lt_one V hRV hdom ⟨z, h21 z.2⟩).symm.trans (hmax _))
    · exact Slicing.mem_hensLocalPolyAtOrigin_of_mem_coeffField (IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩)
    · obtain ⟨v, rfl⟩ := chartVarIdxToVarIdx_surjective hr hDr w
      rw [← hvals v]
      exact Slicing.var_mem_hensLocalPolyAtOrigin v

theorem towerChartIsHensOrigin : TowerChartIsHensOrigin (k := k) (Ω := Ω) (E := E) :=
  fun S hSG D hD _L _hL _hLL _Cq _hCq c M hM hm _hDn mp _hmp _hζ eps qx nexp rh je e P =>
    towerChart_isHenselizationAtOrigin S hSG D hD c M hM hm eps mp qx nexp rh je e P

end Foliation.AllRanks.Local.TowerCharts
