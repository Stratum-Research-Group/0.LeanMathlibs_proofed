import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.RemoveIsoBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.RegularityOfLocalSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_mem_center_support_of_isPullbackSeq {X X' : Scheme.{u}} {φ : X' ⟶ X} {t : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'}
    {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (hP : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ t s) :
    ∀ i < t.length, ∃ x, x ∈ (t.center i).support := by
  intro i hi
  obtain ⟨r, e, hlt, -, -, hiff, -, -, hcen⟩ := hP
  obtain ⟨x, hx⟩ := (hiff (r i) (hlt i hi)).2 ⟨i, hi, rfl⟩
  refine ⟨(e i hi.le).inv x, ?_⟩
  rw [hcen i hi, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap]
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at hx
  have h2 : (e i hi.le).hom ((e i hi.le).inv x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [Scheme.Hom.comp_apply, h2]
  exact hx

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_of_flat_of_isPreimmersion {A B : Scheme.{u}} (f : A ⟶ B) [Flat f] [IsPreimmersion f] (a : A)
    (h : IsRegularLocalRing (B.presheaf.stalk (f a))) : IsRegularLocalRing (A.presheaf.stalk a) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion f a
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso f a).1 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_resolutionSeq_top (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hRes : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule Rh) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u})
    (w : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).lastObj) : IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).lastObj.presheaf.stalk w) := by
  have hsm := (hRes (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)).1
  have key : ∀ (T : Scheme.{u}), T = (Rh (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)).lastObj →
      ∀ w : T, IsRegularLocalRing (T.presheaf.stalk w) := by
    intro T hT w
    subst hT
    have := hsm
    exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth
      ((Rh (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)).lastStructMap ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) w
  exact key _ (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_lastObj _) w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_image_of_flat_of_isPreimmersion {A B : Scheme.{u}} (f : A ⟶ B) [Flat f] [IsPreimmersion f] (a : A)
    (h : IsRegularLocalRing (A.presheaf.stalk a)) : IsRegularLocalRing (B.presheaf.stalk (f a)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion f a
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso f a).2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_top_of_mem_range_inl (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hRes : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule Rh) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u})
    {H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H) :
    ∀ (k : ℕ), k = H.length → ∀ q : H.schemeAt k,
      H.projectionToBase k q ∈ Set.range (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) →
      IsRegularLocalRing ((H.schemeAt k).presheaf.stalk q) := by
  obtain ⟨r', e', -, -, htop', -, -, -, -⟩ := hE.1
  intro k hk q hq
  have hk' : k = r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).length := hk.trans htop'.symm
  subst hk'
  obtain ⟨x1, hx1⟩ := hq
  obtain ⟨z, -, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V))
    (g := H.projectionToBase (r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).length)) x1 q hx1
  subst hz2
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_image_of_flat_of_isPreimmersion (pullback.snd _ _) z ?_
  have hz : (e' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).length le_rfl).hom ((e' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).length le_rfl).inv z) = z := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [← hz]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_image_of_flat_of_isPreimmersion _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_resolutionSeq_top R Rh hRes V _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_localSeq_top (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hRes : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule Rh) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u})
    (ξ : V.X) (h : CharZero (V.X.residueField ξ)) [Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h)] [IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h)]
    {H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H) {S : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (R.localScheme V ξ)}
    (hP : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl) S H) :
    ∀ x : S.lastObj, IsRegularLocalRing (S.lastObj.presheaf.stalk x) := by
  obtain ⟨r, e, -, -, htop, -, -, -, -⟩ := hP
  intro x
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_of_flat_of_isPreimmersion (e S.length le_rfl).hom x ?_
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_stalk_of_flat_of_isPreimmersion (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl) (H.projectionToBase (r S.length))) _ ?_
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.isRegularLocalRing_top_of_mem_range_inl R Rh hRes V hE (r S.length) htop _ ?_
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl) (H.projectionToBase (r S.length))
    ((e S.length le_rfl).hom x)), ?_⟩
  have hc := congrArg (fun g => g ((e S.length le_rfl).hom x))
    (pullback.condition (f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ coprod.inl) (g := H.projectionToBase (r S.length)))
  simp only [Scheme.Hom.comp_apply] at hc
  exact hc

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RegularityOfLocalSequences.RegularityOfLocalSequences
