import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.KernelBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etaleLocalInvariant_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariantMul.{u} := by
  intro j R W w XX q J₁ J₂ h₁ h₂ Y y hy a b ha hb hay hby θ hθ hiso
  obtain ⟨O₁, hy₁, e₁⟩ := h₁ Y y hy a b ha hb hay hby θ hθ hiso
  obtain ⟨O₂, hy₂, e₂⟩ := h₂ Y y hy a b ha hb hay hby θ hθ hiso
  refine ⟨O₁ ⊓ O₂, ⟨hy₁, hy₂⟩, fun U hU => ?_⟩
  have a1 := e₁ U (fun x hx => (hU hx).1)
  have a2 := e₂ U (fun x hx => (hU hx).2)
  simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [a1, a2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback {X X' Y Y' : Scheme.{u}} {g : Y' ⟶ Y} {p' : Y' ⟶ X'} {p : Y ⟶ X} {f : X' ⟶ X}
    (h : IsPullback g p' p f) [Flat f] [QuasiCompact p] (I : Y.IdealSheafData) :
    Scheme.Hom.ker ((I.comap g).subschemeι ≫ p') = (Scheme.Hom.ker (I.subschemeι ≫ p)).comap f := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ker_comap_of_flat]
  have h1 : IsPullback (pullback.snd g I.subschemeι) (pullback.fst g I.subschemeι) I.subschemeι g :=
    (IsPullback.of_hasPullback g I.subschemeι).flip
  have h2 := h1.paste_vert h
  rw [← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Scheme.Hom.ker_comp_of_isIso,
    ← h2.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_flat_baseChange : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.TowerIdealFlatBaseChange.{u} := by
  intro X X' T T' f hf ⟨g, hg⟩ hqc d n
  induction n with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal]
  | succ i ih =>
    obtain ⟨hp, -, hc⟩ := hg i
    have := hqc i
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hp, ih, hc, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hp.w]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
