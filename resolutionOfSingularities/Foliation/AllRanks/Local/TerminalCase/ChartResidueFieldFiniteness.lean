import Foliation.AllRanks.Local.TerminalCase.TaylorMapOfResidueField
import Foliation.AllRanks.Local.TowerCharts.TowerChartHens

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

noncomputable abbrev chartResidueField (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : IntermediateField k E :=
  IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω))

theorem up_t_mem_chartResidueField {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (q : Fin S.frame.residueTrdeg) :
    S.residueEvalInv (S.frame.residueCoord q) ∈ chartResidueField S c :=
  IntermediateField.subset_adjoin _ _ ⟨S.frame.residueCoord q, TowerCharts.t_mem_kap hc q, rfl⟩

noncomputable def chartTranscendenceBasis {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : Fin S.frame.residueTrdeg → chartResidueField S c :=
  fun q => ⟨S.residueEvalInv (S.frame.residueCoord q), up_t_mem_chartResidueField hc q⟩

def ChartResidueFieldFinite : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), S.IsStandardRings → ∀ (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart),
    FiniteDimensional (transcendenceSubfield k (chartTranscendenceBasis hc)) (chartResidueField S c)

end Foliation.AllRanks.Local.TerminalCase
