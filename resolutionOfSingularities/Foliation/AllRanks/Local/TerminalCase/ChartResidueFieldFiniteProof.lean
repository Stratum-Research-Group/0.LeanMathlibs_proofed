import Foliation.AllRanks.Local.TerminalCase.ChartResidueFieldFiniteness
import Foliation.AllRanks.Local.TowerCharts.TowerChartResidueField
import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem mem_transcendenceSubfield_iff_mem_adjoin {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (y : chartResidueField S c) :
    y ∈ transcendenceSubfield k (chartTranscendenceBasis hc) ↔ (y : E) ∈ IntermediateField.adjoin k (Set.range S.transcendentalCoordLift) := by
  have hmap : (transcendenceSubfield k (chartTranscendenceBasis hc)).map (chartResidueField S c).val = IntermediateField.adjoin k (Set.range S.transcendentalCoordLift) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp, TowerCharts.lt_eq_tE_rg hS (RuleLists.hasSettingValuationFacts_of_toIsStandardRings hS)]
    rfl
  rw [← hmap, IntermediateField.mem_map]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    obtain rfl : z = y := Subtype.ext hzy
    exact hz

end

theorem chartResidueFieldFinite {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] : ChartResidueFieldFinite (k := k) (Ω := Ω) (E := E) := by
  intro S hS c hc
  obtain ⟨h, hfin⟩ := TowerCharts.finiteDimensional_adjoin_up_kap_over_lt hS (RuleLists.hasSettingValuationFacts_of_toIsStandardRings hS) hc
  let e₁ : IntermediateField.adjoin k (Set.range S.transcendentalCoordLift) ≃+* transcendenceSubfield k (chartTranscendenceBasis hc) :=
    { toFun := fun x => ⟨⟨x, h x.2⟩, (mem_transcendenceSubfield_iff_mem_adjoin hS hc _).2 x.2⟩
      invFun := fun y => ⟨((y : chartResidueField S c) : E), (mem_transcendenceSubfield_iff_mem_adjoin hS hc y).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e₂ : IntermediateField.extendScalars h ≃+* chartResidueField S c :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun y => ⟨y, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_equiv_equiv e₁ e₂ (RingHom.ext fun _ => rfl)

end Foliation.AllRanks.Local.TerminalCase
