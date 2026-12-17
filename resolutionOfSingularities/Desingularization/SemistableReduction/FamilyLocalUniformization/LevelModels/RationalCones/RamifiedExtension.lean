import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
import Desingularization.SemistableReduction.LevelModels.RationalCones.RootOfUniformizer
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_ramified_extension : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsRamifiedLevel.{u} := by
  intro p _ kk _ _ _ g h K _ _ L₂₀ L₂ c hL₂ hc
  obtain ⟨L₀, hpow, hE⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_uniformizer_pow_eq_subfield_sup_adjoin g L₂₀ c hc
  have hex := fun i =>
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_functionFieldForm_of_pow_eq_uniformizer (L₂ i) L₀ c hc (by rw [hpow, ← hL₂ i]) (by rw [hE, ← hL₂ i])
  choose L h1 h2 h3 using hex
  exact ⟨L₀, L, h2, h1, hpow, hE, h3⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
