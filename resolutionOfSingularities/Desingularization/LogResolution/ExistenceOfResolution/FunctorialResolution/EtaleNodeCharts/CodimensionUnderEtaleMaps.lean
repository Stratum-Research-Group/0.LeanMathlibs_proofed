import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.EtaleCodimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimensionUnderEtaleMaps
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_cardinal_eq {a b r s k : ℕ} {t : Cardinal.{u}} (h1 : (a : Cardinal.{u}) + t = r + k)
    (h2 : (b : Cardinal.{u}) + t = s + k) : ∃ n : ℕ, a + n = r + k ∧ b + n = s + k := by
  rw [← Nat.cast_add] at h1 h2
  have hlt : t < Cardinal.aleph0 := by
    refine lt_of_le_of_lt ?_ (Cardinal.natCast_lt_aleph0 (n := r + k))
    rw [← h1]
    exact le_add_self
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hlt
  exact ⟨n, by exact_mod_cast h1, by exact_mod_cast h2⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.codim_add_eq_of_etale (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimEqOfEtaleOverlap.{u} p := by
  intro E E' R R' e e' he he' F a b ha hb z _ _
  obtain ⟨ζ, -, hζ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_minimal_generization z
  have k := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.codim_add_trdeg_eq_of_etale p E R e F a ζ hζ
  have k' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.codim_add_trdeg_eq_of_etale p E' R' e' F b ζ hζ
  by_cases h0 : ((p : ℕ) : F.residueField ζ) = 0
  · obtain ⟨n, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_cardinal_eq (k.1 h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h0)) (k'.1 h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h0))
    omega
  · obtain ⟨n, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_cardinal_eq (k.2 h0) (k'.2 h0)
    omega

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimensionUnderEtaleMaps
