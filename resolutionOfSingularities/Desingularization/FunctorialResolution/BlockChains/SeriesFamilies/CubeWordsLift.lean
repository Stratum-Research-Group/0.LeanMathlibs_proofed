import Desingularization.SemistableReduction.SeriesFamilies.CubeWordsLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeTorusExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeWords
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeWordsLift : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWordsLift k := by
  intro A B i ι _ v N hc z' hz' R _ hdom l hl
  obtain ⟨l₀, rfl, hF⟩ := hl
  have hd := dominates_comap i hdom
  obtain ⟨l₀', hF', e, he, h1, h2⟩ := exists_composeList_lift i v R z' hz' hd A.c.M B.c.M l₀ hc.lifts hF
  obtain ⟨e₀, s, he₀, hs, hdis, hτ, hτv⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWords.exists_torus_expand_of_isCube A B i v N hc
  refine ⟨B.c.tor :: l₀', ⟨l₀', rfl, hF'⟩,
    (Sum.map e₀ e : Fin A.c.tor.N ⊕ (composeList l₀).σ → Fin B.c.tor.N ⊕ (composeList l₀').σ),
    (fun a => Sum.inl (s a) : ι → Fin B.c.tor.N ⊕ (composeList l₀').σ),
    Sum.map_injective.mpr ⟨he₀, he⟩, fun a b h => hs (Sum.inl_injective h), ?_, ?_, ?_⟩
  · intro x a
    cases x with
    | inl x => exact fun h => hdis x a (Sum.inl_injective h)
    | inr x => exact fun h => Sum.inr_ne_inl h
  · intro f
    show compExpand B.c.tor.τ (composeList l₀').τ (i f) = rename (Sum.map e₀ e) (map i.toRingHom (compExpand A.c.tor.τ (composeList l₀).τ f))
    exact compExpand_map_eq_rename_map i.toRingHom he₀ he _ _ _ _ (map_zero _) hτ h1 f
  · intro a
    change compExpand B.c.tor.τ (composeList l₀').τ (v a) = _
    have := Filter.tendstoCofinite_of_injective (Sum.inl_injective (α := Fin B.c.tor.N) (β := (composeList l₀').σ))
    rw [compExpand_eq_rename_inl_of_eq_C _ _ _ (map_zero _) (h2 a), hτv a, rename_eq_mvPowerSeries_rename Sum.inl_injective, map_mul, MvPowerSeries.rename_C,
      map_add, map_one, rename_X]
    rfl

end Desingularization.SemistableReduction.BallFamilies
