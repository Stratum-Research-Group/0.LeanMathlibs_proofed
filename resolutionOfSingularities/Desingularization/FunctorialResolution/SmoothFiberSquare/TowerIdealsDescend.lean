import Desingularization.FunctorialResolution.GenericFiberKernels
import Desingularization.FunctorialResolution.KernelsUnderFlatBaseChange
import Desingularization.FunctorialResolution.LocalChoice.IdealDescent
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ReducedFibers.SmoothBaseChange
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
import Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairFactorization
import Desingularization.FunctorialResolution.SmoothFiberSquare.LocalPairLifts
import Desingularization.FunctorialResolution.SpecStalkMap.Flatness
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothFiberSquare.TowerIdealsDescend
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_snd_le_comap_fst_of_invariant (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] (hAG : _root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.GenericFiberKernelsTrivialOfFlat.{u})
    {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (hy : R.IsGenericUnresolvedPoint Y y)
    (I : (R.localStage Y y).IdealSheafData) (hsupp : (I.support : Set (R.localStage Y y)) ⊆ R.localStageToSpecStalk Y y ⁻¹' {IsLocalRing.closedPoint (Y.variety.X.presheaf.stalk y)})
    (hinv : ∀ (Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (z : Z.variety.X), R.IsGenericUnresolvedPoint Z z → ∀ (c d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (hc : c.morphism z = y) (hd : d.morphism z = y),
      c.morphism ≫ b.morphism = d.morphism ≫ b.morphism → I.comap (R.localStageMapOfEq c z y hc) = I.comap (R.localStageMapOfEq d z y hd)) :
    I.comap (pullback.snd (R.localStageMap b y) (R.localStageMap b y)) ≤
      I.comap (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) := by
  have hI1 : I.comap (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) =
      (pullback.fst (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  have sqAG : IsPullback (pullback.snd (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι)
      (pullback.fst (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι ≫ _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localPairToStalkFiber R hIP p b y)
      (I.subschemeι ≫ R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y) (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) :=
    (IsPullback.of_hasPullback (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι).flip.paste_vert
      (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isPullback_localPair R hIP p b y)
  have := Y.variety.lft
  have : IsLocallyNoetherian Y.variety.X := LocallyOfFiniteType.isLocallyNoetherian Y.variety.s
  have := (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).smooth
  have := (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).smooth
  have : IsLocallyNoetherian (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y))
  have : Flat (Y.variety.X.fromSpecStalk y) := _root_.Desingularization.FunctorialResolution.SpecStalkMap.flat_fromSpecStalk _ _
  have : Flat (pullback.fst (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism (Y.variety.X.fromSpecStalk y)).flip ‹_›
  have : Flat (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) := by unfold _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap; infer_instance
  have hred : IsReduced ((_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y).fiber y) :=
    _root_.Desingularization.FunctorialResolution.ReducedFibers.fiber_isReduced_of_smooth_baseChange (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X Y.variety.X Y.variety.X (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism y y
  have hg : ∀ z : I.subscheme, (I.subschemeι ≫ R.localStageToSpecStalk Y y ≫ Y.variety.X.fromSpecStalk y) z = y := by
    intro z
    have hz : I.subschemeι z ∈ (I.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    have hc : R.localStageToSpecStalk Y y (I.subschemeι z) = IsLocalRing.closedPoint _ := hsupp hz
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hc, Scheme.fromSpecStalk_closedPoint]
  let ι : Type u :=
    {x : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y // _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x = y ∧ ∀ x' : _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y, _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y x' = y → x' ⤳ x → x' = x}
  have hbot := hAG Y.variety.X (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiber hIP p b y) I.subscheme _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberMap hIP p b y) y hred _ _ _ sqAG hg
    ι (fun i ↦ i.1) (fun x' h1 h2 ↦ ⟨⟨x', h1, h2⟩, rfl⟩)
  rw [hI1, ← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, ← hbot]
  refine le_iInf fun i ↦ ?_
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.comap_comp (I.comap (pullback.snd (R.localStageMap b y) (R.localStageMap b y)))]
  have hc := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_stalkFiberPoint hIP p b y i.1 i.2.1
  have hd := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd_stalkFiberPoint R hIP p b y hGS hy i.1 i.2.1
  have hz := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isGen_stalkFiberPoint R hIP p b y hGS hy i.1 i.2.1 i.2.2
  have hu := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.stalkFiberFactor_comp_localPairMap R hIP p b y (pullback.fst (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι) i.1 hc hd
  calc _ = (I.comap (pullback.fst (R.localStageMap b y) (R.localStageMap b y))).comap
        (pullback.fst _ _ ≫ pullback.fst (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) I.subschemeι) := by
        rw [← hu, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
          _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_localPairMap_fst_eq_snd R hIP p b y I hinv _ hc hd hz]
    _ ≤ ⊥ := by
        rw [hI1, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
        exact Scheme.Hom.le_ker_comp _ _

theorem _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_fst_eq_comap_snd_of_invariant (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p]
    {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (hy : R.IsGenericUnresolvedPoint Y y) (I : (R.localStage Y y).IdealSheafData)
    (hsupp : (I.support : Set (R.localStage Y y)) ⊆ R.localStageToSpecStalk Y y ⁻¹' {IsLocalRing.closedPoint (Y.variety.X.presheaf.stalk y)})
    (hinv : ∀ (Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (z : Z.variety.X), R.IsGenericUnresolvedPoint Z z → ∀ (c d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (hc : c.morphism z = y) (hd : d.morphism z = y),
      c.morphism ≫ b.morphism = d.morphism ≫ b.morphism → I.comap (R.localStageMapOfEq c z y hc) = I.comap (R.localStageMapOfEq d z y hd)) :
    I.comap (pullback.fst (R.localStageMap b y) (R.localStageMap b y)) = I.comap (pullback.snd (R.localStageMap b y) (R.localStageMap b y)) := by
  have h := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_snd_le_comap_fst_of_invariant R hGS hIP p _root_.Desingularization.FunctorialResolution.generic_fiber_kernels_trivial_of_flat b y hy I hsupp hinv
  refine le_antisymm ?_ h
  have h2 := Scheme.IdealSheafData.comap_mono (f := (pullbackSymmetry (R.localStageMap b y) (R.localStageMap b y)).hom) h
  simp only [← Scheme.IdealSheafData.comap_comp, pullbackSymmetry_hom_comp_fst,
    pullbackSymmetry_hom_comp_snd] at h2
  exact h2

end

section

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.towerIdealsDescendAt_of_goodSmooth (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] :
    _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt R := by
  intro X Y b y ξ hb hy _ D hok hinv
  have hpe := _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.comap_fst_eq_comap_snd_of_invariant R hGS hIP p b y hy D.center hok.1.le
    (fun Z z hz c d hc hd h => (hinv Z z hz c d hc hd h).1)
  subst hb
  have := R.flat_localMap b y
  have := R.surjective_localMap b y
  have := R.isAffineHom_localMap b y
  exact _root_.Desingularization.FunctorialResolution.comap_map_of_descent_datum _root_.Desingularization.FunctorialResolution.ker_flat_base_change (R.localStageMap b y) D.center hpe

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.towerIdealsDescend_of_goodSmooth_of_pullbacks (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerIdealsDescend.{u} :=
  fun _ _ _ p _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.towerIdealsDescendAt_of_goodSmooth R hGS hIP p

end

end

end Desingularization.FunctorialResolution.SmoothFiberSquare.TowerIdealsDescend
