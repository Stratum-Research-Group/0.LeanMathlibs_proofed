import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerOfPGroup
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem quotientIsTower_of_towerProperties {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p) (hD : ConstantDisplacementOnQuotient k p) : QuotientIsTower k p := by
  intro j P _ _ _ hP β Δ ρ hρ hΔ hβ
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)] at hn ⊢
    exact hP.triv _ fun h => hn (by rw [h, map_zero])
  obtain ⟨N, hN⟩ := card_eq_prime_pow hΔ hρ htriv
  obtain ⟨H, hH, w, hw, hinv, hlin⟩ := exists_isArtinSchreierTower_of_card_eq_pow hT hC hD hP hρ hΔ hβ hN N le_rfl
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hN])
  have hs : seriesTuples hΔ H = Δ := by
    rw [htop]; simp [seriesTuples]
  refine ⟨N, w, hw, ?_, hs ▸ hinv, hlin⟩
  rw [← hΔ.fin.cast_ncard_eq, ← Nat.card_coe_set_eq, hN]

end Desingularization.LogResolution.FiberSystems
