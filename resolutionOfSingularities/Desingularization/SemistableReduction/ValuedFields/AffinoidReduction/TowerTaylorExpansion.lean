import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TowerExpansionNorm
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem taylorExpansion_tower {p : ℕ} [Fact p.Prime] : taylorTower.{u} p := by
  intro j P Q _ _ _ _ _ O ξ hO hξ r w w' hw hw'0 hw'
  obtain ⟨-, hwm, ht⟩ := TowerTaylor.tower_expansion O ξ hO hξ r w hw
  convert ht using 1
  funext m
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, hw'0, TowerTaylor.coeff_comparisonMatrix O ξ (hwm m 0)]
    have hz : (⟨coeff 0 (TowerTaylor.derivative w m), hwm m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (TowerTaylor.derivative w m) = 0
        rw [coeff_zero_eq_constantCoeff_apply, TowerTaylor.derivation_const])
    rw [hz, map_zero]
  · have hm := hwm m I
    rw [TowerTaylor.coeff_derivation, if_neg hI, sub_zero] at hm
    rw [hw' m I ⟨hasseDeriv I (w m), hm⟩ hI rfl, TowerTaylor.coeff_comparisonMatrix O ξ (hwm m I)]
    congr 1
    apply Subtype.ext
    show hasseDeriv I (w m) = coeff I (TowerTaylor.derivative w m)
    rw [TowerTaylor.coeff_derivation, if_neg hI, sub_zero]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
