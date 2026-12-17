import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusExpansionCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionRenaming
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeWordsExist : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWordsExist k := by
  intro A B i ι _ v N hc z' hz' R _ hdom l hl
  obtain ⟨l₀, rfl, hF⟩ := hl
  have hd := dominates_comap i hdom
  obtain ⟨l₀', hF', e, he, h1, h2⟩ := exists_wordExpansion_renameVars_of_liftsFamilies i v R z' hz' hd A.c.M B.c.M l₀ hc.lifts hF
  obtain ⟨e₀, s, he₀, hs, hdis, hτ, hτv⟩ := exists_torus_expansion_of_isCube A B i v N hc
  refine ⟨B.c.tor :: l₀', ⟨l₀', rfl, hF'⟩,
    (Sum.map e₀ e : Fin A.c.tor.N ⊕ (wordExpansion l₀).σ → Fin B.c.tor.N ⊕ (wordExpansion l₀').σ),
    (fun a => Sum.inl (s a) : ι → Fin B.c.tor.N ⊕ (wordExpansion l₀').σ),
    Sum.map_injective.mpr ⟨he₀, he⟩, fun a b h => hs (Sum.inl_injective h), ?_, ?_, ?_⟩
  · intro x a
    cases x with
    | inl x => exact fun h => hdis x a (Sum.inl_injective h)
    | inr x => exact fun h => Sum.inr_ne_inl h
  · intro f
    show compExpansion B.c.tor.τ (wordExpansion l₀').τ (i f) = renameVars (Sum.map e₀ e) (map i.toRingHom (compExpansion A.c.tor.τ (wordExpansion l₀).τ f))
    exact compExpansion_map_renameVars i.toRingHom he₀ he _ _ _ _ (map_zero _) hτ h1 f
  · intro a
    change compExpansion B.c.tor.τ (wordExpansion l₀').τ (v a) = _
    rw [compExpansion_eq_renameVars_of_map_eq_C _ _ _ (map_zero _) (h2 a), hτv a, renameVars_eq_rename Sum.inl_injective, map_mul, rename_C,
      map_add, map_one, rename_X]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
