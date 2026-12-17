import Foliation.AllRanks.Local.TowerCharts.TowerChartDimension

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E} {mp : ℕ} {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ} {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
  {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
  {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
  {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}

theorem towerChart_isChart_of_hens (hSG : IsGradedStandard S) (hD : SameTowerData S D) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M)
    (hH : Statement.RationalCharts.IsHenselizationAtOrigin
      (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh je e P).κ
      (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh je e P).R
      (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh je e P).vars) :
    (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh je e P).IsChart where
  transcendenceBasis_mem := towerChart_tt_mem_kappa hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hm.1 _
  transcendenceBasis_algebraicIndependent := towerChart_tt_algebraicIndependent hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) _
  κ_fin := finiteDimensional_adjoin_up_kap_over_lt hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hm.1
  isHenselizationAtOrigin := hH
  trdeg_eq := towerChart_trdeg_eq hSG hD hm.1 hM _
  r_eq_finrank_divisibleValueGroup := towerChart_r_eq_finrank hSG.toIsStandardRings hD _
  residue_isAlgebraic := towerChart_residue_isAlgebraic hSG hD hM hm
  A_subset_R := A_mem_towerChart_R hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hD hL hM hm _
  n_mem := n_mem_towerChart_R hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hD hM hm _
  norm_toAmbient_le_one := norm_ev_le_one hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm
  not_isUnit_iff_norm_toAmbient_lt_one := not_isUnit_iff_norm_ev_lt_one hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm
  toAmbient_A := ev_eq_rho_of_mem_A hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hD hM hm

end Foliation.AllRanks.Local.TowerCharts

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem towerChartIsRationalWithRoots_of_hens_condB (hH : TowerChartIsHensOrigin (k := k) (Ω := Ω) (E := E)) (hB : TowerChartCondBExists (k := k) (Ω := Ω) (E := E)) :
    TowerChartIsRationalWithRoots (k := k) (Ω := Ω) (E := E) := by
  intro S hSG D hD L hL hLL Cq hCq c M hM hm hDn mp hmp hζ
  obtain ⟨rh, je, e, P, he, hcb, hroot⟩ := hB S hSG D hD L hL hLL Cq hCq c M hM hm hDn mp hmp hζ
  obtain ⟨ζ, hζ1, hζ2⟩ := hζ
  refine ⟨evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm), scaledGamCoeff S c mp, expLatticeCoeff S c M D.numBoundary, rh, je, e, P,
    fun z => rfl, ⟨?_, ?_, hcb, ?_, ?_⟩, hroot⟩
  · exact towerChart_isChart_of_hens hSG hD hL hM hm
      (hH S hSG D hD L hL hLL Cq hCq c M hM hm hDn mp hmp ⟨ζ, hζ1, hζ2⟩ _ _ _ _ _ _ _)
  · exact towerChart_condA hSG hD hL hLL hM hm hmp rh je e P
  · exact towerChart_quotientCondition hSG hD hL hM hm _ he
  · exact towerChart_primitiveRoot_cond hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hm.1 hD hmp hζ1 hζ2 _ _ _ _ _ _ _

theorem towerChartIsRationalType_of_hens_condB (hH : TowerChartIsHensOrigin (k := k) (Ω := Ω) (E := E)) (hB : TowerChartCondBExists (k := k) (Ω := Ω) (E := E)) :
    TowerChartIsRationalType (k := k) (Ω := Ω) (E := E) :=
  towerChartIsRationalType_of_withRoots (towerChartIsRationalWithRoots_of_hens_condB hH hB)

end Foliation.AllRanks.Local.TowerCharts
