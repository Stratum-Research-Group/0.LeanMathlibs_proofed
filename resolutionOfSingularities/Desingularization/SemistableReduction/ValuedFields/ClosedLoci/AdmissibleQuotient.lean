import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.NormNatCast
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerChains
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem admissibleQuotient_exists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : towerOfExtensions.{u} p) (hC : cyclicLayer.{u} p) (hD : constantDisplacement k p) : quotientTower k p := by
  intro j P _ _ _ hP β Δ ρ hρ hΔ hβ
  haveI := completeSpace_of_sphericallyComplete hP.sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1 := by
    intro n hn
    exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.norm_natCast_of_not_dvd p fun h => hn ((CharP.cast_eq_zero_iff P p n).2 h)
  obtain ⟨N, hN⟩ := card_eq_pow hΔ hρ htriv
  obtain ⟨H, hH, w, hw, hinv, hlin⟩ := exists_chain_of_tower hT hC hD hP hρ hΔ hβ hN N le_rfl
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hN])
  have hs : sectionOf hΔ H = Δ := by
    rw [htop]; simp [sectionOf]
  refine ⟨N, w, hw, ?_, hs ▸ hinv, hlin⟩
  rw [← hΔ.fin.cast_ncard_eq, ← Nat.card_coe_set_eq, hN]

end Desingularization.SemistableReduction.RegularModels.HullDynamics
