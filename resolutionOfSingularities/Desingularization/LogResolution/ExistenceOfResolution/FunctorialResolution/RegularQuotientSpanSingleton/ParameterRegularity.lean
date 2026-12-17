import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParameterRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection_flat (h1 : 1 ≤ r0) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) :=
  MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p r0 h1).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection_isAffineHom : IsAffineHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip
    (inferInstance : IsAffineHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isLocallyNoetherian_rootTorsor : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0) := by
  have := E.lft
  have : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.locallyOfFiniteType_rootPowerMap r0)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0 ≫ E.s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsor_regular_and_param_not_mem_sq (h1 : 1 ≤ r0) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0) (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    IsSMulRegular ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.stalk x) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0)) := by
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection_flat E r0 h1
  have hφ := Flat.stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) x
  obtain ⟨k, rfl⟩ : ∃ k, r0 = k + 1 := ⟨r0 - 1, by omega⟩
  set gτ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E (k + 1))
  set gω := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.germ ⊤ x trivial ((pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p (k + 1))).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))
  set a := E.EE.presheaf.germ ⊤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x) trivial E.T
  have hga : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).stalkMap x a = gτ ^ (k + 1) * gω := by
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).germ_stalkMap_apply ⊤ x trivial]
    change (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.germ ⊤ x trivial ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).appTop E.T) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pullback_param_eq_pow_mul_unitCoord, map_mul, map_pow]
  have hτm : gτ ∈ maximalIdeal _ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.mem_zeroLocus_singleton_iff _ _).mp hx
  have ham : a ∈ maximalIdeal (E.EE.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x)) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2 := hu.map ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).stalkMap x).hom
    change IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).stalkMap x a) at h2
    rw [hga] at h2
    have h3 := isUnit_of_mul_isUnit_left h2
    rw [isUnit_pow_iff (by omega)] at h3
    exact ((IsLocalRing.mem_maximalIdeal _).mp hτm) h3
  have hqx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x ∈ E.EE.zeroLocus (U := ⊤) {E.T} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.mem_zeroLocus_singleton_iff _ _).mpr ham
  have ha2 := E.T_param _ hqx
  have ha0 : a ≠ 0 := fun h => ha2 (by change a ∈ _; rw [h]; exact Submodule.zero_mem _)
  have := E.reg ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x)
  have := _root_.IsRegularLocalRing.isDomain (E.EE.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x))
  have hreg : IsSMulRegular (E.EE.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)) x)) a := fun y z hyz => mul_left_cancel₀ ha0 hyz
  algebraize [((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E (k + 1)).stalkMap x).hom]
  have hreg' := hreg.of_flat (S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.stalk x)
  have e1 : algebraMap _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.stalk x) a = (gτ ^ k * gω) * gτ := by
    rw [show algebraMap _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E (k + 1)).presheaf.stalk x) a = gτ ^ (k + 1) * gω from hga, pow_succ]
    ring
  rw [e1] at hreg'
  exact hreg'.of_mul

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParameterRegularity
