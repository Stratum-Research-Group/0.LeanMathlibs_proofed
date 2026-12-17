import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SingularImage
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberResolution.RationalFiberResolution
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.MarkedSequenceOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.RemoveIsoBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReduced
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReducedSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : (R.T V).Y j ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} := (R.T V).p j ≫ V.s

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Scheme.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiber (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ Spec (CommRingCat.of (ULift.{u} ℚ)) :=
  pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Scheme.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⨿ (R.T V).Y j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_towerStructureMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerStageVariety R V j).lft

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.quasiCompact_towerStructureMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerStageVariety R V j).qc

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isReduced_rationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsReduced (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberReducedFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isReduced_tower_stage R V j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.quasiCompact_towerStructureMap R V)).1

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_rationalFiberMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberReducedFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isReduced_tower_stage R V j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.quasiCompact_towerStructureMap R V)).2.1

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.quasiCompact_rationalFiberMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberReducedFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isReduced_tower_stage R V j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_towerStructureMap R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.quasiCompact_towerStructureMap R V)).2.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) :=
  (Rh (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)).withoutIsoBlowups

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V)) (H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)) : Prop :=
  _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) σ H ∧
    ∀ i < H.length, ((H.center i).support : Set (H.schemeAt i)) ⊆
      Set.range (pullback.snd (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase i)).base

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) :=
  if h : ∃ H, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H then h.choose else _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.emptySequenceOfBlowups _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isExtensionOf_extendedResolutionSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (h : ∃ H, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq, dif_pos h]
  exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isUnit_intCast_stalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) [CharZero (V.X.residueField ξ)] (n : ℤ) (hn : n ≠ 0) :
    IsUnit (n : V.X.presheaf.stalk ξ) := by
  have : CharZero (IsLocalRing.ResidueField (V.X.presheaf.stalk ξ)) := ‹CharZero (V.X.residueField ξ)›
  have h1 : IsLocalRing.residue (V.X.presheaf.stalk ξ) (n : V.X.presheaf.stalk ξ) ≠ 0 := by
    rw [map_intCast]
    exact Int.cast_ne_zero.mpr hn
  by_contra hu
  exact h1 ((IsLocalRing.residue_eq_zero_iff _).mpr hu)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ratToStalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} ⟶ V.X.presheaf.stalk ξ :=
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}.hom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isLocalization_intCastRat.{u}
  CommRingCat.ofHom (IsLocalization.lift (M := nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u})
    (g := (Int.castRingHom (V.X.presheaf.stalk ξ)).comp (ULift.ringEquiv : _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} ≃+* ℤ).toRingHom)
    (fun y => by
      have hy : (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).down ≠ 0 := by
        intro h0
        apply nonZeroDivisors.ne_zero y.2
        exact ULift.ext h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isUnit_intCast_stalk V ξ _ hy))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) : R.localScheme V ξ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V :=
  pullback.lift (pullback.fst _ _) (R.localSchemeToSpecStalk V ξ ≫ Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ratToStalk V ξ h))
    (specULiftZIsTerminal.hom_ext _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : R.localScheme V ξ ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V :=
  if h : CharZero (V.X.residueField ξ) then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl else pullback.fst _ _ ≫ coprod.inr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient, dif_pos h]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (R.localScheme V ξ) :=
  if h : ∃ t, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) then h.choose else _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.emptySequenceOfBlowups _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq_isPullbackSeq (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X)
    (h : ∃ t, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V)) :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq R Rh V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extendedResolutionSeq R Rh V) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localResolutionSeq, dif_pos h]
  exact h.choose_spec

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
