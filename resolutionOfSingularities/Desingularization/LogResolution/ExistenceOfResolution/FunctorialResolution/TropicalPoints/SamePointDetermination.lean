import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.PrimeIdealSets
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.SamePointDetermination
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.same_point_determined_of_centre_determined {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCentreDetermines.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointDetermines.{u} p := by
  intro E W ρ hρ φ φ' hφ hφ' hc w hD hw hw'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isNoetherian_of_isModelMap E ρ hρ
  have hsb : w ∈ (⊥ : W.IdealSheafData).support := by
    rw [Scheme.IdealSheafData.support_bot]
    trivial
  have hst : w ∉ (⊤ : W.IdealSheafData).support := by
    rw [Scheme.IdealSheafData.support_top]
    exact fun h => h
  have hbot := (hw ⊥).mpr hsb
  have hbot' := (hw' ⊥).mpr hsb
  have htop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_top_eq_zero hφ (J := ⊤) (fun e => hst ((hw ⊤).mp e))
  have htop' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_top_eq_zero hφ' (J := ⊤) (fun e => hst ((hw' ⊤).mp e))
  obtain ⟨c, hcen⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_point_of_isPrimeIdealSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isPrimeIdealSet_ne_zero hφ (by rw [hbot]; exact ENNReal.top_ne_zero) htop)
  obtain ⟨c', hcen'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_point_of_isPrimeIdealSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isPrimeIdealSet_ne_zero hφ' (by rw [hbot']; exact ENNReal.top_ne_zero) htop')
  exact h E W ρ hρ φ φ' hφ hφ' hc w c c' hD hw hw' hcen hcen'

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.SamePointDetermination
