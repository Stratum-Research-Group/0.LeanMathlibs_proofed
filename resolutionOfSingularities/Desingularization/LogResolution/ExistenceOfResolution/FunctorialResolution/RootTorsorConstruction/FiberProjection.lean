import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.OffParameterZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.PullbackLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.germ_param_ne_zero (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (y : E.I.subscheme) :
    E.I.subscheme.presheaf.germ ⊤ y trivial (E.I.subschemeι.appTop E.T) ≠ 0 := by
  intro h0
  obtain ⟨W, hyW, iU, iV, hW⟩ := E.I.subscheme.presheaf.germ_eq (U := ⊤) (V := ⊤) y trivial trivial (E.I.subschemeι.appTop E.T) 0
    (by rw [h0, map_zero])
  rw [map_zero] at hW
  obtain ⟨W', hW'o, hW'⟩ := (E.I.subschemeι.isClosedEmbedding).isInducing.isOpen_iff.mp W.2
  have hyW' : E.I.subschemeι.base y ∈ W' := by
    have : y ∈ E.I.subschemeι.base ⁻¹' W' := by rw [hW']; exact hyW
    exact this
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := E.EE.isBasis_affineOpens.exists_subset_of_mem_open hyW' hW'o
  have hle : E.I.subschemeι ⁻¹ᵁ V ≤ W := by
    intro z hz
    have : z ∈ E.I.subschemeι.base ⁻¹' W' := hVW hz
    rw [hW'] at this
    exact this
  have hnat := congrArg (fun φ => φ.hom E.T) (E.I.subschemeι.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  have hzero : E.I.subschemeι.app V (E.EE.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op E.T) = 0 := by
    rw [hnat]
    have key : ∀ (j : E.I.subschemeι ⁻¹ᵁ V ⟶ ⊤),
        E.I.subscheme.presheaf.map j.op (E.I.subschemeι.appTop E.T) = 0 := by
      intro j
      rw [show j = homOfLE hle ≫ iU from Subsingleton.elim _ _, op_comp, Functor.map_comp, CommRingCat.comp_apply, hW,
        map_zero]
    exact key _
  have hmem : E.EE.presheaf.map (homOfLE le_top).op E.T * 1 ∈ E.I.ideal ⟨V, hV⟩ := by
    rw [mul_one, ← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker]
    exact hzero
  have h1 := E.torsionFree ⟨V, hV⟩ 1 hmem
  rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, map_one] at h1
  have := congrArg (E.I.subscheme.presheaf.germ (E.I.subschemeι ⁻¹ᵁ V) y hyV) h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

variable (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme ⟶ E.I.subscheme :=
  (E.I.comapIso (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0))).hom ≫ pullback.snd (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) E.I.subschemeι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection_comm : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι ≫ pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0 ≫ E.I.subschemeι := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection, ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc, pullback.condition]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isPullback_fiberProjection :
    IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0) (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) E.I.subschemeι :=
  IsPullback.of_iso_pullback ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection_comm E r0⟩ _ (Scheme.IdealSheafData.comapIso_hom_fst _ _) rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_fiberProjection (h1 : 1 ≤ r0) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0) :=
  MorphismProperty.of_isPullback (P := @Flat) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isPullback_fiberProjection E r0)
    (MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p r0 h1).1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.eq_zero_of_germ_rootParam_mul_eq_zero (h1 : 1 ≤ r0) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme) (s : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z)
    (hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0)) * s = 0) :
    s = 0 := by
  set ι := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι
  set ω := ι.appTop ((pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))
  have e1 : ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) ^ r0 * ω = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).appTop (E.I.subschemeι.appTop E.T) := by
    rw [← map_pow, ← map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pullback_param_eq_pow_mul_unitCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection_comm]
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_fiberProjection E r0 h1
  have hφ := Flat.stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0) z
  set a := E.I.subscheme.presheaf.germ ⊤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).base z) trivial (E.I.subschemeι.appTop E.T)
  have ha : a ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.germ_param_ne_zero E _
  have := (E.normal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).base z)).1
  have hreg : IsSMulRegular (E.I.subscheme.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).base z)) a :=
    fun x y hxy => mul_left_cancel₀ ha hxy
  algebraize [((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).stalkMap z).hom]
  have hreg' := hreg.of_flat (S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z)
  have hga : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).appTop (E.I.subschemeι.appTop E.T)) =
      algebraMap _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z) a :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.fiberProjection E r0).germ_stalkMap_apply ⊤ z trivial _).symm
  rw [← e1, map_mul, map_pow] at hga
  set gτ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial (ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0))
  set gω := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial ω
  obtain ⟨k, hk⟩ : ∃ k, r0 = k + 1 := ⟨r0 - 1, by omega⟩
  apply hreg'
  change algebraMap _ _ a * s = algebraMap _ _ a * 0
  rw [← hga, mul_zero, show gτ ^ r0 = gτ ^ k * gτ by rw [← pow_succ, ← hk]]
  linear_combination (gτ ^ k * gω) * hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.mem_pulledBackIdeal_of_rootParam_mul_mem (h1 : 1 ≤ r0) (U : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).affineOpens) (g : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0, U.1))
    (hg : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.map (homOfLE le_top).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) * g ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).ideal U) :
    g ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).ideal U := by
  rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker] at hg ⊢
  rw [map_mul] at hg
  have hnat := congrArg (fun φ => φ.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0))
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.naturality (homOfLE (le_top : U.1 ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  rw [hnat] at hg
  refine TopCat.Presheaf.section_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.sheaf _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.app U g) 0
    (fun z hz => ?_)
  have hg' := congrArg ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ _ z hz) hg
  rw [map_mul, map_zero, TopCat.Presheaf.germ_res_apply] at hg'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.eq_zero_of_germ_rootParam_mul_eq_zero E r0 h1 z _ hg'
  exact this.trans (map_zero _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_param_nonZeroDivisor_on_fiber : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootParamNonZeroDivisorOnFiber.{u} p := fun E r0 h1 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.mem_pulledBackIdeal_of_rootParam_mul_mem E r0 h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
