import Foliation.AllRanks.Local.TowerCharts.TowerChartKapEnlargement
import Foliation.AllRanks.Local.RuleLists.ChartRulesMet
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.ThickTowers.DerivedRequirements
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.BoundedCase.GoodChartStatements

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists Curves.Local.Uniformization

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable section

theorem towerChartExists : TowerChartExists (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L hL Cq hCq Mf hMf Q hQ
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  obtain ⟨Qup, hQup, hall⟩ := exists_rules_forcing_meetsTowerChartRules S hSG L hL Cq hCq
  obtain ⟨Q0, hQ0, -, hmeet⟩ := hall Mf hMf
  have hQQ : (Q.union (Qup.union Q0)).IsAdmissible S.frame := isAdmissible_union hQ (isAdmissible_union hQup hQ0)
  have hC1 := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hD1 : ValueGroupAndRankBounds S.residueField S.frame := hC1.2.2.2.2.2.2.2.2.2.1
  have hL8 : ExistsChartWithRequirements S.residueField S.frame := hC1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTw : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1
  obtain ⟨c0, hc0, -, hm⟩ := hL8 S.extendedTower hTw (Q.union (Qup.union Q0)).required (Q.union (Qup.union Q0)).latticeExponents
    (Q.union (Qup.union Q0)).maxIdealExponents (Q.union (Qup.union Q0)).residueConstants
    (fun b _ => {db | IsBlockData S.residueField (S.extendedTower.stageField S.frame b) (S.extendedTower.generator b) db})
    hQQ.1 hQQ.2.1 hQQ.2.2.1 hQQ.2.2.2.1 hQQ.2.2.2.2 (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb)
    (fun _ _ g0 rho0 hg0 => exists_fine_blockData hS.frame_standard.2 hD1.2.2.1 _ _ g0 rho0 hg0)
  have hmQQ : (Q.union (Qup.union Q0)).Meets c0 := hm
  obtain ⟨hmQ, hm'⟩ := meets_and_of_meets_union hmQQ
  obtain ⟨hmU, hm0⟩ := meets_and_of_meets_union hm'
  have hR := hmeet c0 hc0 hmU hm0
  obtain ⟨c', -, ha, hrho, -, hc', hR', hQm, -, mp, hmp, ζ, hζ, hprim⟩ :=
    towerChartResidueFieldEnlargementExists S hSG L hL Cq hCq c0 (Mf c0.dataPairs) (fun i => (hMf _ i).1) hR
  have hdat : c'.dataPairs = c0.dataPairs := by
    funext p; simp [TowerChart.dataPairs, ha, hrho]
  refine ⟨c', hc', hQm Q hmQ, ?_, mp, hmp, ζ, hζ, hprim⟩
  rw [hdat]; exact hR'

end

end Foliation.AllRanks.Local.TowerCharts
