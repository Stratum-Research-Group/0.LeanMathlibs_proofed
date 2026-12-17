import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentExists
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.germ_subscheme_parameter_ne_zero (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (y : Er.I.subscheme) :
    Er.I.subscheme.presheaf.germ ⊤ y trivial (Er.I.subschemeι.appTop Er.T') ≠ 0 := by
  intro h0
  obtain ⟨W, hyW, iU, iV, hW⟩ := Er.I.subscheme.presheaf.germ_eq (U := ⊤) (V := ⊤) y trivial trivial
    (Er.I.subschemeι.appTop Er.T') 0 (by rw [h0, map_zero])
  rw [map_zero] at hW
  obtain ⟨W', hW'o, hW'⟩ := (Er.I.subschemeι.isClosedEmbedding).isInducing.isOpen_iff.mp W.2
  have hyW' : Er.I.subschemeι.base y ∈ W' := by
    have : y ∈ Er.I.subschemeι.base ⁻¹' W' := by rw [hW']; exact hyW
    exact this
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := Er.EE.isBasis_affineOpens.exists_subset_of_mem_open hyW' hW'o
  have hle : Er.I.subschemeι ⁻¹ᵁ V ≤ W := by
    intro z hz
    have : z ∈ Er.I.subschemeι.base ⁻¹' W' := hVW hz
    rw [hW'] at this
    exact this
  have hnat := congrArg (fun φ => φ.hom Er.T')
    (Er.I.subschemeι.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  have hzero : Er.I.subschemeι.app V
      (Er.EE.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op Er.T') = 0 := by
    rw [hnat]
    have key : ∀ (j : Er.I.subschemeι ⁻¹ᵁ V ⟶ ⊤),
        Er.I.subscheme.presheaf.map j.op (Er.I.subschemeι.appTop Er.T') = 0 := by
      intro j
      rw [show j = homOfLE hle ≫ iU from Subsingleton.elim _ _, op_comp, Functor.map_comp,
        CommRingCat.comp_apply, hW, map_zero]
    exact key _
  have hmem : Er.EE.presheaf.map (homOfLE le_top).op Er.T' * 1 ∈ Er.I.ideal ⟨V, hV⟩ := by
    rw [mul_one, ← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker]
    exact hzero
  have h1 := Er.torsionFree ⟨V, hV⟩ 1 hmem
  rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, map_one] at h1
  have := congrArg (Er.I.subscheme.presheaf.germ (Er.I.subschemeι ⁻¹ᵁ V) y hyV) h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero {Y : Scheme.{u}} [IsReduced Y] (f : Γ(Y, ⊤))
    (hf : ∀ y : Y, Y.presheaf.germ ⊤ y trivial f ≠ 0) : Dense (Y.basicOpen f : Set Y) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  let O' : Y.Opens := ⟨O, hO⟩
  have h0 : Y.basicOpen (Y.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op f) = ⊥ := by
    rw [Scheme.basicOpen_res]
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hzb
    have : z ∈ O ∩ (Y.basicOpen f : Set Y) := ⟨hz, hzb⟩
    rw [hne] at this
    exact this
  rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at h0
  apply hf x
  rw [← Y.presheaf.germ_res (homOfLE (le_top : O' ≤ ⊤)) x hx, CommRingCat.comp_apply, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.isNoetherian_of_finiteType_over_localization {Y : Scheme.{u}} (str : Y ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    [LocallyOfFiniteType str] [QuasiCompact str] : IsNoetherian Y := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian str
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace str
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.normalized_blowup_of_fiber_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiberExists.{u} p := by
  intro E hFl K
  have := E.lft; have := E.qc
  let str := E.I.subschemeι ≫ E.s
  have : IsNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.isNoetherian_of_finiteType_over_localization str
  have : IsReduced E.I.subscheme := E.red
  have : Flat str := hFl
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.exists_normalizedBlowup p E.I.subscheme str
    (E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.germ_param_ne_zero E)) (fun y hy => E.regOff y ?_) K
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not]
  have : y ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := by
    rw [Scheme.preimage_basicOpen]; exact hy
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.exists_flat_finiteType_structure_map (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E) :
    ∃ str : Er.I.subscheme ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), Flat str ∧ LocallyOfFiniteType str := by
  obtain ⟨hpb, -, -, hI, -⟩ := h
  have hq : Flat q := MorphismProperty.of_isPullback (P := @Flat) hpb.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p Er.r0 Er.r0_pos).1
  have hql : LocallyOfFiniteType q :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpb.flip
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.locallyOfFiniteType_rootPowerMap Er.r0)
  have := E.lft
  have hFl' : Flat (E.I.subschemeι ≫ E.s) := hFl
  generalize Er.I = J at hI ⊢
  subst hI
  have hpI : IsPullback (E.I.comap q).subschemeι
      ((E.I.comapIso q).hom ≫ pullback.snd q E.I.subschemeι) q E.I.subschemeι :=
    IsPullback.of_iso_pullback ⟨by
      rw [← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc,
        pullback.condition]⟩ _
      (Scheme.IdealSheafData.comapIso_hom_fst _ _) rfl
  have h1 : Flat ((E.I.comapIso q).hom ≫ pullback.snd q E.I.subschemeι) :=
    MorphismProperty.of_isPullback (P := @Flat) hpI hq
  have h2 : LocallyOfFiniteType ((E.I.comapIso q).hom ≫ pullback.snd q E.I.subschemeι) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpI hql
  exact ⟨((E.I.comapIso q).hom ≫ pullback.snd q E.I.subschemeι) ≫ E.I.subschemeι ≫ E.s,
    inferInstance, inferInstance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.normalization_of_fiber_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizationOfFiberExists.{u} p := by
  intro E Er q t hFl hUp
  obtain ⟨str, hstr, hlft⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.exists_flat_finiteType_structure_map E Er q t hUp.1 hFl
  have := Er.lft; have := Er.qc
  have : IsNoetherian Er.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.isNoetherian_of_finiteType_over_localization (Er.I.subschemeι ≫ Er.s)
  have : IsReduced Er.I.subscheme := Er.red
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.exists_normalizedBlowup p Er.I.subscheme str
    (Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T'))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.germ_subscheme_parameter_ne_zero Er)) (fun y hy => Er.regOff y ?_) ⊤
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not]
  have : y ∈ Er.I.subschemeι ⁻¹ᵁ Er.EE.basicOpen Er.T' := by
    rw [Scheme.preimage_basicOpen]; exact hy
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.descent_exists_of_lift_grading_weight (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentLiftExists.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentGradingExists.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentWeightIdealsExist.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumExists.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.descent_exists_of_normalization_and_blowup p _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.normalization_of_fiber_exists _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.normalized_blowup_of_fiber_exists hL hG hW

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
