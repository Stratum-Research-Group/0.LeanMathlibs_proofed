import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.RemoveIsoBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IsoBlowupRemovalBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.CoproductRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isRegularLocalRing_stalk_iff_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    IsRegularLocalRing (B.presheaf.stalk (f a)) ↔ IsRegularLocalRing (A.presheaf.stalk a) := by
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isClosed_range_coprod_inl (X Y : Scheme.{u}) : IsClosed (Set.range (coprod.inl : X ⟶ X ⨿ Y).base) := by
  have h : Set.range (coprod.inl : X ⟶ X ⨿ Y).base = (Set.range (coprod.inr : Y ⟶ X ⨿ Y).base)ᶜ :=
    (isCompl_range_inl_inr X Y).eq_compl
  rw [h]
  exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isLocallyNoetherian_blowupSeq_obj {X : Scheme.{u}} [IsLocallyNoetherian X] (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) :
    ∀ i ≤ s.length, IsLocallyNoetherian (s.schemeAt i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact isLocallyNoetherian_of_isOpenImmersion s.isoZero.hom
  | succ i ih =>
    intro hi
    have := ih (Nat.le_of_succ_le hi)
    have hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.tower.map (homOfLE (Nat.le_succ i)).op) (s.center i) :=
      s.isBlowup i (Nat.lt_of_succ_le hi)
    have := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    exact LocallyOfFiniteType.isLocallyNoetherian (s.tower.map (homOfLE (Nat.le_succ i)).op)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isNoetherianRing_ulift_int : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isLocallyNoetherian_rationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) :=
  LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isLocallyNoetherian_towerStage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian ((R.T V).Y j) :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.locallyOfFiniteType_towerStructureMap R V
  LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isLocallyNoetherian_ambientScheme (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) := by
  rw [isLocallyNoetherian_iff_openCover (coprodOpenCover.{u, 0} (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) ((R.T V).Y j))]
  rintro (⟨⟩ | ⟨⟩)
  · exact (inferInstance : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V))
  · exact (inferInstance : IsLocallyNoetherian ((R.T V).Y j))

end

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq_center_ne_top (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    ∀ i < (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).length, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).center i ≠ ⊤ :=
  fun _ hi => _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center_ne_top _ hi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isClosed_range_inl_ambient (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) :
    IsClosed (Set.range (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V).base) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isClosed_range_coprod_inl _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isLocallyNoetherian_extension_obj (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)) :
    ∀ i ≤ H.length, IsLocallyNoetherian (H.schemeAt i) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isLocallyNoetherian_blowupSeq_obj H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isRegularLocalRing_stalk_inl_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) :
    IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V).presheaf.stalk ((coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) z)) ↔
      IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V).presheaf.stalk z) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.isRegularLocalRing_stalk_iff_of_isIso _ z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extension_centersOver_nonRegularLocus (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hR : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule Rh)
    (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SingularLocusSubsetNonRegularLocus.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V))
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H) : H.CentersLieOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)) := by
  obtain ⟨⟨r, e, -, -, -, hiff, hfst, -, hcen⟩, hsupp⟩ := hH
  intro i hi x hx
  obtain ⟨p, rfl⟩ := hsupp i hi hx
  have hp : p ∈ ((H.center i).comap (pullback.snd (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase i))).support :=
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hx
  obtain ⟨jj, hjj, rfl⟩ := (hiff i hi).1 ⟨p, hp⟩
  set s := Rh (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) with hs
  set q := (e jj hjj.le).inv.base p with hqdef
  have hq : q ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).center jj).support := by
    rw [hcen jj hjj]
    refine _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr ?_
    rw [hqdef, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    exact hx
  have hstr : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).projectionToBase jj).base q = (pullback.fst _ _ : pullback
      (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase (r jj)) ⟶ _).base p := by
    rw [← hfst jj hjj.le, hqdef, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
  have hcond : (H.projectionToBase (r jj)).base ((pullback.snd (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V)
      (H.projectionToBase (r jj))).base p) = (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V).base
      ((pullback.fst _ _ : pullback (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase (r jj)) ⟶ _).base p) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  obtain ⟨-, -, -, -, hcenS, -⟩ := hR (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)
  have hsing : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).projectionToBase jj).base q ∈
      ((_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.smoothLocusComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) : TopologicalSpace.Closeds (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V)) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V)) := by
    have hlt : s.nontrivialIndex jj < s.length := s.nontrivialIndex_lt_length hjj
    have h1 := hcenS (s.nontrivialIndex jj) hlt q hq
    have key := congrArg (fun g : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).schemeAt jj ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V => g.base q)
      (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_projectionToBase s jj)
    simp only at key
    rw [show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).projectionToBase jj).base q = (s.projectionToBase (s.nontrivialIndex jj)).base q from key]
    exact h1
  have hnr := hRS (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) hsing
  show ¬ IsRegularLocalRing _
  rw [hcond, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isRegularLocalRing_stalk_inl_iff, ← hstr]
  exact hnr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isNowhereDense_extension_center (Rh : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}) (hR : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule Rh)
    (hND : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ResolutionCentersNowhereDense.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V))
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsExtensionOf R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V) H) :
    ∀ i < H.length, IsNowhereDense (((H.center i).support : Set (H.schemeAt i))) := by
  obtain ⟨⟨r, e, -, -, -, hiff, -, -, hcen⟩, hsupp⟩ := hH
  intro i hi
  have hcl : IsClosed ((H.center i).support : Set (H.schemeAt i)) := (H.center i).support.isClosed
  show interior (closure _) = ∅
  rw [hcl.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxA : x ∈ ((H.center i).support : Set (H.schemeAt i)) := interior_subset hx
  obtain ⟨p, rfl⟩ := hsupp i hi hxA
  have hp : p ∈ ((H.center i).comap (pullback.snd (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase i))).support :=
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hxA
  obtain ⟨jj, hjj, rfl⟩ := (hiff i hi).1 ⟨p, hp⟩
  set s := Rh (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) with hs
  set f := (e jj hjj.le).hom ≫ pullback.snd (coprod.inl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ambientScheme R V) (H.projectionToBase (r jj)) with hf
  have hW : IsOpen (f.base ⁻¹' interior ((H.center (r jj)).support : Set (H.schemeAt (r jj)))) :=
    isOpen_interior.preimage f.continuous
  have hWsub : f.base ⁻¹' interior ((H.center (r jj)).support : Set (H.schemeAt (r jj))) ⊆
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).center jj).support : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).schemeAt jj)) := by
    intro z hz
    rw [hcen jj hjj]
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr
      (interior_subset (s := ((H.center (r jj)).support : Set (H.schemeAt (r jj)))) hz)
  have hne : (e jj hjj.le).inv.base p ∈ f.base ⁻¹' interior ((H.center (r jj)).support : Set (H.schemeAt (r jj))) := by
    show (f.base ((e jj hjj.le).inv.base p)) ∈ interior ((H.center (r jj)).support : Set (H.schemeAt (r jj)))
    rw [hf, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    exact hx
  have hnd : IsNowhereDense (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).center jj).support : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).schemeAt jj)) :=
    hND Rh hR (ULift.{u} ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V) (s.nontrivialIndex jj) (s.nontrivialIndex_lt_length hjj)
  have h0 := interior_maximal (hWsub.trans subset_closure) hW
  rw [show interior (closure _) = (∅ : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalResolutionSeq R Rh V).schemeAt jj)) from hnd] at h0
  exact h0 hne

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.CoproductRegularity.CoproductRegularity
