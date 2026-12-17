import Desingularization.SemistableReduction.TaylorPolydiscs.SubgroupArtinSchreierTower
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem existsTowerQuotient {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p) (hD : ConstantDisplacementOnQuotient k p) : ExistsTowerQuotient k p := by
  intro j P _ _ _ hP β Δ ρ hρ hΔ hβ
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  letI := compGroup hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)] at hn ⊢
    exact hP.triv _ fun h => hn (by rw [h, map_zero])
  obtain ⟨N, hN⟩ := card_eq_prime_pow hΔ hρ htriv
  obtain ⟨H, hH, w, hw, hinv, hlin⟩ := exists_subgroup_isArtinSchreierTower hT hC hD hP hρ hΔ hβ hN N le_rfl
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hN])
  have hs : subgroupTuples hΔ H = Δ := by
    rw [htop]; simp [subgroupTuples]
  refine ⟨N, w, hw, ?_, hs ▸ hinv, hlin⟩
  rw [← hΔ.fin.cast_ncard_eq, ← Nat.card_coe_set_eq, hN]

end Desingularization.SemistableReduction.UniversalPolydiscs
