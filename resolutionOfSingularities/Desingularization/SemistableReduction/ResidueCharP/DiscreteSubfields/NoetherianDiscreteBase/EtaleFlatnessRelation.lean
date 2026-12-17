import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleFlatLift
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etaleFlatnessRelationOfFiniteLevel_of_isNoetherianRing_fg {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (hN : ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K), A.FG → IsNoetherianRing A) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel vk := by
  intro K _ _ σ _ τ A B t hτ _ hA hK hB hX hC ht b hb c hc x hb0 hx _ hbx
  have : IsNoetherianRing A := hN K A hA.1
  let ι : A →+* K := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  have hr : ∀ z : K, z ∈ Set.range ι ↔ z ∈ A :=
    fun z => ⟨by rintro ⟨a, rfl⟩; exact a.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  let φ : B →+* MvPowerSeries σ K := B.val.toRingHom
  obtain ⟨j, hj, hjφ⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_flat_lift_of_etale τ hτ ι hι (fun a d => (hr _).mpr (hK _ a.2 d)) t ht φ hX hC
    (fun z d => (hr _).mpr (hB _ z.2 d))
  obtain ⟨n, a, y, hy, h1, hxa⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_sum_eq_one_mul_mem_range_of_mul_eq ι hι φ j hj hjφ ⟨b, hb⟩ ⟨c, hc⟩ x (fun d => (hr _).mpr (hx d)) hb0 hbx
  refine ⟨n, a, y, fun l d => (hr _).mp (hy l d), h1, fun l => ?_⟩
  obtain ⟨w, hw⟩ := hxa l
  show x * φ (a l) ∈ B
  rw [← hw]
  exact w.2

theorem etaleFlatnessRelation_of_isNoetherianRingChartsAtLevels (h : IsNoetherianRingChartsAtLevels.{u}) : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel vk :=
  fun kk _ g B L => etaleFlatnessRelationOfFiniteLevel_of_isNoetherianRing_fg L.valuation fun K _ _ A hA => h kk g B L K A (Or.inl hA)

theorem etaleFlatnessRelationOfFiniteLevel_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel vk := etaleFlatnessRelation_of_isNoetherianRingChartsAtLevels isNoetherianRingChartsAtLevels

end Desingularization.SemistableReduction.LevelIdeals
